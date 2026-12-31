#!/usr/bin/env python3
"""Regression tests for the ranking of unconnected definitions.

Run with:

    PYTHONPATH=scripts python3 scripts/test_decl_leads.py
"""

import json
import unittest

import decl_leads


def decl(name, kind="def", type=(), value=(), res="term", proj=False, auto=False, mod="M"):
    return json.dumps({"name": name, "kind": kind, "mod": mod, "type": list(type),
                       "value": list(value), "res": res, "proj": proj, "auto": auto})


def leads(*lines, roadmaps=None):
    data = decl_leads.build(decl_leads.load(lines), roadmaps or {}, 100)
    return {(r["a"], r["b"]): r for r in data["leads"]}


# `f` and `g` each meet `hub` in a theorem, and never each other.
BASE = [decl("f", value=["Nat.add"]), decl("g", value=["Nat.mul"]), decl("hub", value=["Nat.sub"]),
        decl("t1", "theorem", ["f", "hub"]), decl("t2", "theorem", ["g", "hub"])]


class RankingTest(unittest.TestCase):
    def test_a_shared_partner_makes_a_lead(self):
        self.assertEqual(list(leads(*BASE)), [("f", "g")])
        self.assertEqual(leads(*BASE)["f", "g"]["via"], ["hub"])

    def test_the_partners_listed_are_the_rarest_and_all_are_counted(self):
        lines = [decl("f"), decl("g"), *(x for i in range(7) for x in (
            decl(f"c{i}"), decl(f"f{i}", "theorem", ["f", f"c{i}"]),
            decl(f"g{i}", "theorem", ["g", f"c{i}"])))]
        lines += [decl("u"), decl("t", "theorem", ["u", "c0"])]   # so `c0` is the most common
        lead = leads(*lines)["f", "g"]
        self.assertEqual((lead["shared"], lead["via"]), (7, ["c1", "c2", "c3", "c4", "c5"]))
        self.assertEqual([e["partner"] for e in lead["evidence"]], lead["via"])

    def test_the_theorems_behind_a_shared_partner_are_named_in_full(self):
        E = "EpsilonEridani."
        lines = [decl(E + "f"), decl("g"), decl(E + "hub"),
                 # `t1` mentions `f` only through a generated declaration.
                 decl(E + "t1", "theorem", [E + "t1.match_1", E + "hub"]),
                 decl(E + "t1.match_1", type=[E + "f"]), decl("t2", "theorem", ["g", E + "hub"])]
        (lead,) = leads(*lines).values()
        self.assertEqual((lead["a"], lead["b"], lead["names"]), ("f", "g", [E + "f", "g"]))
        self.assertEqual(lead["evidence"], [{"partner": E + "hub", "theorems": [E + "t1", "t2"]}])

    def test_a_theorem_stating_both_removes_it(self):
        self.assertNotIn(("f", "g"), leads(*BASE, decl("t3", "theorem", ["f", "g"])))

    def test_a_definition_built_from_the_other_is_not_a_lead(self):
        lines = [decl("g", value=["mid"]), decl("mid", value=["f"])]
        rest = [x for x in BASE if '"g", "kind": "def"' not in x]
        self.assertNotIn(("f", "g"), leads(*rest, *lines))

    def test_types_and_structure_fields_are_partners_only(self):
        lines = [decl("T", res="type"), decl("p", proj=True), decl("t3", "theorem", ["T", "f"]),
                 decl("t4", "theorem", ["p", "f"]), decl("t5", "theorem", ["T", "p", "g"])]
        self.assertEqual(list(leads(*BASE, *lines)), [("f", "g")])

    def test_a_common_partner_counts_less(self):
        lines = [decl("u"), decl("v"), decl("rare"), decl("t3", "theorem", ["u", "rare"]),
                 decl("t4", "theorem", ["v", "rare"]),
                 *(x for i in range(5) for x in
                   (decl(f"x{i}"), decl(f"s{i}", "theorem", [f"x{i}", "hub"])))]
        got = leads(*BASE, *lines)
        self.assertGreater(got["u", "v"]["score"], got["f", "g"]["score"])

    def test_the_lines_for_upstream_constants_are_skipped(self):
        line = json.dumps({"name": "Nat.add", "mod": "Init.Prelude", "upstream": True})
        self.assertEqual(list(leads(*BASE, line)), [("f", "g")])

    def test_references_through_generated_declarations_count(self):
        lines = [x for x in BASE if '"t2"' not in x]
        lines += [decl("t2", "theorem", ["t2.match_1", "hub"]), decl("t2.match_1", type=["g"])]
        self.assertIn(("f", "g"), leads(*lines))


class AnnotationTest(unittest.TestCase):
    def test_a_relation_proved_for_a_twin_is_named(self):
        """The case that prompted this: `isospinConj` and `speciesSwapFlavor` (#719)."""
        lines = [decl("swapA", value=["swap", "comap", "perm"]),
                 decl("swapB", value=["swap", "comap", "perm"]),
                 decl("F2", value=["sum"]), decl("hub", value=["norm"]),
                 decl("a", "theorem", ["swapA", "hub"]), decl("b", "theorem", ["F2", "hub"]),
                 decl("F2_swapB", "theorem", ["F2", "swapB"])]
        (bridge,) = leads(*lines)["F2", "swapA"]["twin_bridges"]
        self.assertEqual((bridge["twin"], bridge["theorem"]), ("swapB", "F2_swapB"))

    def test_linked_through_a_proof(self):
        self.assertFalse(leads(*BASE)["f", "g"]["linked"])
        self.assertTrue(leads(*BASE, decl("t3", "theorem", ["f"], ["g"]))["f", "g"]["linked"])

    def test_roadmaps_are_those_of_both_modules(self):
        lines = [x.replace('"mod": "M"', '"mod": "N"') if '"g", "kind"' in x else x for x in BASE]
        got = leads(*lines, roadmaps={"M": {"A", "B"}, "N": {"B", "C"}})
        self.assertEqual(got["f", "g"]["roadmaps"], ["B"])


class RoadmapTest(unittest.TestCase):
    def test_labels_follow_renames(self):
        log = ("\x01feat: new (#3)\x02\n\nM\tEpsilonEridani/New.lean\n"
               "\x01refactor: move (#2)\x02\n\n"
               "R095\tEpsilonEridani/Old.lean\tEpsilonEridani/New.lean\n"
               "\x01feat: old (#1)\x02\n\nA\tEpsilonEridani/Old.lean\n\x01no number\x02\n")
        self.assertEqual(decl_leads.roadmaps_by_module(log, {1: "First", 3: "Third"}),
                         {"EpsilonEridani.New": {"First", "Third"}})


class LoadTest(unittest.TestCase):
    def test_generated_names_are_marked(self):
        decls = decl_leads.load([decl("f"), decl("f.eq_1", "theorem")])
        self.assertEqual({n: d["auto"] for n, d in decls.items()}, {"f": False, "f.eq_1": True})


if __name__ == "__main__":
    unittest.main()
