#!/usr/bin/env python3
"""Regression tests for the published declaration graph and the analyses run on it in the browser.

The analyses are JavaScript (web/static_files/decl-graph.js), run here with node, which the GitHub
runners have.

Run with:

    PYTHONPATH=scripts python3 scripts/test_decl_graph.py
"""

import json
import pathlib
import shutil
import subprocess
import unittest

import decl_graph
import decl_leads

SCRIPT = pathlib.Path(__file__).parent.parent / "web" / "static_files" / "decl-graph.js"
E = "EpsilonEridani."


def decl(name, kind="def", type=(), value=(), assumes=(), concludes=(), res="term", mod="A",
         **flags):
    """One line of DeclGraph.lean, with every name in `assumes` and `concludes` in the statement."""
    return json.dumps({"name": name, "kind": kind, "mod": E + mod,
                       "type": sorted({*type, *assumes, *concludes}), "value": list(value),
                       "assumes": list(assumes), "concludes": list(concludes), "res": res,
                       "proj": False, "auto": False, "private": False, **flags})


def upstream(name, mod):
    return json.dumps({"name": name, "mod": mod, "upstream": True})


class ExportTest(unittest.TestCase):
    def names(self, data, key, name):
        return [data["names"][i] for i in data[key][data["names"].index(name)]]

    def test_references_become_positions_and_upstream_comes_last(self):
        data = decl_graph.build([decl("g", "theorem", ["Up.x"], ["f"], concludes=["f"]), decl("f"),
                                 upstream("Up.x", "Physlib.X")])
        self.assertEqual(data["names"], ["f", "g", "Up.x"])
        self.assertEqual([data["modules"][m] for m in data["module"]],
                         [E + "A", E + "A", "Physlib.X"])
        self.assertEqual(self.names(data, "statement", "g"), ["f", "Up.x"])
        self.assertEqual(self.names(data, "proof", "g"), [])
        self.assertEqual(self.names(data, "concludes", "g"), ["f"])

    def test_private_declarations_stay_under_their_own_name(self):
        data = decl_graph.build([decl("_private.EpsilonEridani.A.0.w", auto=True, private=True),
                                 decl("_private.EpsilonEridani.A.0.w.match_1", auto=True,
                                      private=True),
                                 decl("h._proof_1", auto=True, value=["_private.EpsilonEridani.A.0.w"]),
                                 decl("h", value=["h._proof_1"])])
        self.assertEqual(data["names"], ["w", "h"])
        self.assertEqual(data["private"], [0])
        self.assertEqual(self.names(data, "proof", "h"), ["w"])


@unittest.skipUnless(shutil.which("node"), "node is not installed")
class AnalysisTest(unittest.TestCase):
    def run_js(self, name, lines):
        code = (f"const D = require({json.dumps(str(SCRIPT))});"
                "let s = ''; process.stdin.on('data', d => s += d).on('end', () =>"
                f"console.log(JSON.stringify(D.{name}(D.index(JSON.parse(s))))));")
        out = subprocess.run(["node", "-e", code], input=json.dumps(decl_graph.build(lines)),
                             check=True, text=True, stdout=subprocess.PIPE).stdout
        return json.loads(out)

    def labels(self, name, *lines):
        return [r["label"] for r in self.run_js(name, lines)]

    def test_boundary_finds_a_file_about_physlib_used_elsewhere(self):
        lines = [upstream("Lorentz.Vector", "Physlib.Vector"),
                 decl(E + "a", type=["Lorentz.Vector"]),
                 decl("Lorentz.Vector.b", type=["Lorentz.Vector"]),
                 decl(E + "user", value=[E + "a"], mod="B")]
        rows = self.run_js("boundary", lines)
        self.assertEqual([r["label"] for r in rows], ["A"])
        self.assertEqual(rows[0]["note"],
                         "used by 1 file, rests on no others; 1 of 2 names still under EpsilonEridani")
        self.assertEqual(self.labels("boundary", *lines[:3]), [])

    def test_boundary_leaves_out_a_file_resting_on_much_of_the_library(self):
        lines = [upstream("Lorentz.Vector", "Physlib.Vector"),
                 *(decl(f"c{i}", value=[f"c{i + 1}"] if i < 3 else [], mod=f"C{i}")
                   for i in range(4)),
                 decl("a", type=["Lorentz.Vector"], value=["c0"]),
                 decl("b", type=["Lorentz.Vector"]), decl("user", value=["a"], mod="B")]
        self.assertEqual(self.labels("boundary", *lines), [])
        self.assertEqual(self.labels("boundary", *lines[:1], *lines[2:5], *(
            x.replace('"c0"', '"c1"') for x in lines[5:])), ["A"])

    PRED = [decl("P", res="prop"), decl("t", "theorem", assumes=["P"])]

    def test_an_assumption_nothing_provides_is_listed(self):
        self.assertEqual(self.labels("examples", *self.PRED), ["P"])
        self.assertEqual(self.labels("examples", self.PRED[0]), [])

    def test_deriving_it_from_itself_is_not_an_example(self):
        self.assertEqual(self.labels("examples", *self.PRED, decl(
            "mono", "theorem", assumes=["P"], concludes=["P"])), ["P"])

    def test_a_theorem_or_a_private_example_provides_it(self):
        self.assertEqual(self.labels("examples", *self.PRED, decl(
            "_private.EpsilonEridani.A.0.w", "theorem", concludes=["P"], auto=True,
            private=True)), [])

    STRUCT = [decl("S", "structure", res="type"), decl("S.mk", "ctor", concludes=["S"]),
              decl("S.x", assumes=["S"], proj=True), decl("t", "theorem", assumes=["S"])]

    def test_a_structure_needs_an_instance_not_just_its_constructor(self):
        self.assertEqual(self.labels("examples", *self.STRUCT), ["S"])
        self.assertEqual(self.labels("examples", *self.STRUCT,
                                     decl("t2", "theorem", value=["S.mk"])), [])

    def test_a_field_provides_its_type_only_if_its_structure_has_an_example(self):
        lines = [*self.STRUCT, decl("Big", "structure", res="type"),
                 decl("Big.toS", assumes=["Big"], concludes=["S"], proj=True),
                 decl("t3", "theorem", assumes=["Big"])]
        self.assertEqual(self.labels("examples", *lines), ["Big", "S"])
        self.assertEqual(self.labels("examples", *lines, decl("big", concludes=["Big"])), [])

    def test_relied_on_counts_theorems_downstream(self):
        rows = self.run_js("reliedOn", [decl("f"), decl("g", value=["f"]),
                                        decl("t", "theorem", ["g"])])
        self.assertEqual([(r["label"], r["theorems"]) for r in rows], [("f", 1), ("g", 1)])
        self.assertEqual(rows[0]["note"], "1 theorem downstream, 1 direct use")

    def test_unused_leaves_out_private_definitions_and_notation(self):
        self.assertEqual(self.labels(
            "unused", decl("f"), decl("g"), decl("t", "theorem", ["g"]),
            decl("_private.EpsilonEridani.A.0.w", auto=True, private=True),
            upstream("Lean.ParserDescr", "Init.Prelude"), decl("n", type=["Lean.ParserDescr"])),
            ["f"])

    def explain(self, name, lines, leads=None):
        """The first finding: its text, with declarations by name, and its lists by title."""
        code = (f"const D = require({json.dumps(str(SCRIPT))});"
                "let s = ''; process.stdin.on('data', d => s += d).on('end', () => {"
                "const { graph, leads } = JSON.parse(s), g = graph && D.index(graph);"
                f"console.log(JSON.stringify(D.explain(g, '{name}', D.{name}(leads || g)[0]))); }});")
        graph = decl_graph.build(lines) if lines else None
        out = subprocess.run(["node", "-e", code], input=json.dumps({"graph": graph, "leads": leads}),
                             check=True, text=True, stdout=subprocess.PIPE).stdout
        found = json.loads(out)
        return self.flat(found["text"]), {x["title"]: x["items"] for x in found["lists"]}

    def flat(self, parts):
        return "".join(x if isinstance(x, str) else f"`{x['name']}`" for x in parts)

    def test_explaining_an_assumption_names_what_assumes_it(self):
        text, lists = self.explain("examples", [*self.PRED, decl(
            "mono", "theorem", assumes=["P"], concludes=["P"], mod="B")])
        self.assertIn("The predicate `P` heads the type of a hypothesis or argument in "
                      "2 declarations (2 theorems) in 2 files. Apart from constructors", text)
        self.assertEqual([x["name"] for x in lists["With it as a hypothesis or argument"]],
                         ["mono", "t"])
        self.assertEqual([x["name"] for x in lists["Of these, with it in the conclusion too"]],
                         ["mono"])

    def test_explaining_a_boundary_file_names_the_physlib_constants_and_the_users(self):
        text, lists = self.explain("boundary", [
            upstream("Lorentz.Vector", "Physlib.Vector"), decl(E + "a", type=["Lorentz.Vector"]),
            decl("Lorentz.Vector.b", type=["Lorentz.Vector"]),
            decl(E + "user", value=[E + "a"], mod="B")])
        self.assertEqual(text, "All 2 declarations of this file in the graph refer to Physlib in "
                               "their statements. Declarations of 1 other file here refer to this file.")
        (constant,) = lists["Physlib constants its statements refer to"]
        self.assertEqual((constant["name"], constant["note"]), ("Lorentz.Vector", ["in 2 statements"]))
        self.assertEqual([x["name"] for x in lists["Names under EpsilonEridani"]], [E + "a"])
        self.assertEqual(lists["Files here that refer to it"], [{"module": E + "B"}])

    def test_explaining_uses_names_the_direct_ones(self):
        lines = [decl("f"), decl("g", value=["f"]), decl("t", "theorem", ["g"])]
        text, lists = self.explain("reliedOn", lines)
        self.assertIn("1 theorem in the graph leads back to `f`", text)
        self.assertEqual([x["name"] for x in lists["Direct references"]], ["g"])
        _, lists = self.explain("unused", [decl("f"), decl("h", value=["f"])])
        self.assertEqual([x["name"] for x in lists["Declarations here it refers to"]], ["f"])

    # `c` has a namesake outside `EpsilonEridani`, and `t1` mentions `f` through a generated name.
    PAIR = [decl(E + "f", value=["x", "y"]), decl(E + "g", value=["z"]), decl(E + "c"), decl("c"),
            decl(E + "f2", value=["x", "y"]),
            decl(E + "t1", "theorem", [E + "t1.match_1", E + "c"]),
            decl(E + "t1.match_1", type=[E + "f"]),
            decl(E + "t2", "theorem", [E + "g", E + "c"]),
            decl(E + "t3", "theorem", [E + "f2", E + "g"]),
            decl("_private.EpsilonEridani.A.0.both", "theorem", [E + "f", E + "g"], auto=True,
                 private=True)]

    def pair_leads(self):
        data = decl_leads.build(decl_leads.load(self.PAIR), {}, 100)
        return {"leads": [r for r in data["leads"] if (r["a"], r["b"]) == ("f", "g")]}

    def test_explaining_a_pair_names_the_theorems_behind_it(self):
        text, lists = self.explain("unconnected", self.PAIR, self.pair_leads())
        self.assertIn("does not look at private theorems", text)
        self.assertEqual([x["name"] for x in lists["Private theorems that mention both"]], ["both"])
        (partner,) = lists["Definitions each is mentioned with"]
        self.assertEqual((partner["name"], self.flat(partner["note"])),
                         (E + "c", f"with the first in `{E}t1`; with the second in `{E}t2`"))
        self.assertEqual({x["module"] for x in partner["note"] if isinstance(x, dict)}, {E + "A"})
        (bridge,) = lists["Theorems that mention one with a definition similar to the other"]
        self.assertEqual(bridge["name"], E + "t3")
        self.assertIn(f"mentions `{E}g` and `{E}f2`", self.flat(bridge["note"]))

    def test_a_pair_is_explained_without_the_graph_or_full_names(self):
        """The published pairs can be older than the page."""
        (lead,) = self.pair_leads()["leads"]
        _, lists = self.explain("unconnected", [], {"leads": [lead]})
        self.assertEqual([x["name"] for x in lists["Definitions each is mentioned with"]], [E + "c"])
        old = {k: v for k, v in lead.items() if k not in ("names", "evidence", "shared")}
        _, lists = self.explain("unconnected", self.PAIR, {"leads": [old]})
        # Not looked up: the graph has another `c`.
        self.assertEqual(lists["Definitions each is mentioned with, at most five, those with the "
                               "fewest partners first"], [{"name": "c"}])

    def test_a_pair_says_how_many_partners_are_not_listed(self):
        (lead,) = self.pair_leads()["leads"]
        text, lists = self.explain("unconnected", self.PAIR, {"leads": [{**lead, "shared": 7}]})
        self.assertIn("7 other definitions are mentioned with each of the two", text)
        self.assertIn("Definitions each is mentioned with, the 1 of 7 with the fewest partners", lists)


if __name__ == "__main__":
    unittest.main()
