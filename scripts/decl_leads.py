#!/usr/bin/env python3
"""Rank pairs of definitions that no theorem connects, from the declaration graph.

Input is the JSON-lines graph `scripts/DeclGraph.lean` writes from the compiled library. Output is
`decl-leads.json`: pairs of project definitions that appear together in no theorem statement but
share at least one partner, a third definition each appears with in some statement. Best first, each
with what a reader needs to accept or discard it. Left out: types and structure fields, and pairs
where one definition is built from the other. Pairs with no shared partner are never listed.

* **Score.** Two definitions rank high when both share theorem statements with the same third
  definitions, a common third definition counting less (the Adamic-Adar index: the sum over shared
  partners of `1 / log(number of partners)`). This was validated prospectively in #719.
* **`twin_bridges`.** The score cannot see that two definitions express one operation, so a
  relation proved for a near-copy of `a` looks missing for `a`. A *twin* is a definition built from
  nearly the same constants (idf-weighted cosine at least `TWIN`); when a theorem connects `b` to a
  twin of `a`, the lead names it. Read that theorem first: the lead may be closed already. Not a
  filter: on the benchmark, leads with a twin were connected later about as often as the others.
  When `a` and `b` are twins of each other, `twin` equals `with`, and `theorem` is just one that
  states that definition: it connects nothing.
* **`shared`, `via`.** The number of shared partners, and the at most `VIA` of them with the fewest
  partners of their own, fewest first.
* **`names`, `evidence`.** The full names of `a` and `b`, and for each definition in `via` the first
  theorem, by name, whose statement mentions it with `a`, and the first that mentions it with `b`.
  Names here and in `twin_bridges` are full, so that they identify a declaration; `a`, `b` and `via`
  leave out `EpsilonEridani.`. Private theorems are not looked at, for these or for the ranking.
* **`linked`.** A theorem already relates the two one definition further down, or inside its proof.
* **`roadmaps`.** Roadmaps that have worked on the modules of both definitions, from the
  `roadmap/<Area>` labels of the merged pull requests that touched them. New mathematics needs a
  roadmap target; this says where to look for one, not that there is one. (The layers in the module
  graph are too sparse for this: they name a module of both definitions for 1% of the leads.)

A lead is a place to look, not a result: on the benchmark about 5% of the top 2,000 were connected
by a theorem within six days.

Pure stdlib, like the other generators, so CI needs no pip install.

Usage: decl_leads.py decl-graph.jsonl --out decl-leads.json [--root REPO]
                     [--pr-data pr-snapshot.json] [--top N]

`--root` is the checkout of this repository (default `.`) whose commit is recorded as
`library_commit` and whose history gives the pull requests that touched each module, so it needs
full history. Without `--pr-data`, `roadmaps` is empty.
"""

from __future__ import annotations

import argparse
import collections
import datetime as dt
import json
import math
import pathlib
import re
import subprocess

from roadmap_progress import area_of, git_head, load_prs

LIB = "EpsilonEridani."
CONCEPTS = {"def", "structure", "inductive", "class", "opaque"}
TWIN = 0.8
VIA = 5
# Compiler-generated names that the kernel-level flags in DeclGraph.lean do not catch.
AUTO = re.compile(
    r"(\._proof_\d+|\.proof_\d+|\.match_\d+|\.eq_\d+|\.eq_def|\.congr_eq_\d+|\.injEq|\.inj|"
    r"\.sizeOf_spec|\._sizeOf_\w+|\.noConfusion\w*|\.rec|\.recOn|\.casesOn|\.below|\.brecOn|"
    r"\._simp_\d+|\.ctorIdx|\.ctorElim\w*|\._unsafe_rec|\._sunfold|\._unary|\._mutual|"
    r"\.splitter|\.elim|\.toCtorIdx|\.ofNat|\.fun_cases\w*|\.induct\w*|\.ext_iff|\.ext)$")


def load(lines) -> dict[str, dict]:
    """The project's declarations by name."""
    decls = {}
    for line in lines:
        r = json.loads(line)
        if r.get("upstream"):
            continue
        r["auto"] = r["auto"] or bool(AUTO.search(r["name"]))
        decls[r["name"]] = r
    return decls


def contract(decls: dict[str, dict]) -> dict[str, tuple[set, set]]:
    """`(statement, proof-only)` references of each hand-written declaration, with every reference
    to a compiler-generated declaration replaced by what that one refers to."""
    def expand(names, own):
        out, seen, todo = set(), set(), list(names)
        while todo:
            x = todo.pop()
            if x in seen:
                continue
            seen.add(x)
            if x in decls and decls[x]["auto"]:
                todo += decls[x]["type"] + decls[x]["value"]
            else:
                out.add(x)
        return out - {own}

    graph = {}
    for n, d in decls.items():
        if not d["auto"]:
            ty = expand(d["type"], n)
            graph[n] = (ty, expand(d["value"], n) - ty)
    return graph


class Library:
    """The definitions of the library and the theorems that connect them."""

    def __init__(self, decls, graph):
        self.decls, self.graph = decls, graph
        concepts = {n for n in graph if decls[n]["kind"] in CONCEPTS}
        # Types and structure fields connect almost everything, so they are partners only.
        self.units = sorted(n for n in concepts
                            if decls[n]["res"] != "type" and not decls[n]["proj"])
        self.built_from = {n: (graph[n][0] | graph[n][1]) & concepts for n in concepts}
        self.partners = collections.defaultdict(set)   # definition -> definitions it meets
        self.stated = collections.defaultdict(set)     # definition -> theorems stating it
        self.near = collections.defaultdict(set)       # ... or something built from it one step up
        self.proof = collections.defaultdict(set)      # ... or using it in the proof
        for t, (ty, val) in graph.items():
            if decls[t]["kind"] != "theorem":
                continue
            direct = ty & concepts
            for x in direct:
                self.stated[x].add(t)
                self.partners[x] |= direct
            for x in direct.union(*(self.built_from[x] for x in direct)):
                self.near[x].add(t)
            for x in (ty | val) & concepts:
                self.proof[x].add(t)
        for x in self.partners:
            self.partners[x].discard(x)

    def ancestors(self, n):
        """Every project definition `n` is built from."""
        seen, todo = set(), [n]
        while todo:
            for y in self.built_from[todo.pop()] - seen:
                seen.add(y)
                todo.append(y)
        return seen

    def ranked(self):
        """`(score, a, b)`, best first, over pairs no theorem states together."""
        units = set(self.units)
        weight = {c: 1 / math.log(len(p)) for c, p in self.partners.items() if len(p) > 1}
        out = []
        above = {a: self.ancestors(a) for a in self.units}
        for a in self.units:
            score = collections.Counter()
            for c in sorted(self.partners[a]):
                for b in self.partners[c]:
                    if b > a and b in units:
                        score[b] += weight[c]
            out += [(s, a, b) for b, s in score.items()
                    if b not in self.partners[a] and b not in above[a] and a not in above[b]]
        return sorted(out, key=lambda r: (-r[0], r[1], r[2]))

    def twins(self):
        """Definition -> definitions built from nearly the same constants, with the cosine."""
        words = {n: self.graph[n][0] | self.graph[n][1] for n in self.units}
        having = collections.defaultdict(list)
        for n, ws in words.items():
            for w in ws:
                having[w].append(n)
        idf = {w: math.log(len(words) / len(ns)) for w, ns in having.items()}
        norm = {n: math.sqrt(sum(idf[w] ** 2 for w in ws)) for n, ws in words.items()}
        out = {}
        for n, ws in words.items():
            dot = collections.Counter()
            for w in ws:
                for m in having[w]:
                    dot[m] += idf[w] ** 2
            out[n] = {m: s / (norm[n] * norm[m]) for m, s in dot.items()
                      if m != n and norm[n] * norm[m] and s >= TWIN * norm[n] * norm[m]}
        return out


def read_log(root: pathlib.Path) -> str:
    """Commits touching the library, newest first: `\\x01subject\\x02`, `--name-status` lines."""
    return subprocess.run(
        ["git", "-C", str(root), "log", "--format=%x01%s%x02", "--name-status", "-M", "--",
         "EpsilonEridani"], check=True, text=True, stdout=subprocess.PIPE).stdout


def roadmaps_by_module(log: str, areas: dict[int, str]) -> dict[str, set[str]]:
    """Current module name -> roadmaps of the merged pull requests that touched its file, given
    `areas`, pull request -> roadmap. Renames are followed; the log needs full history."""
    out, now = collections.defaultdict(set), {}
    for commit in log.split("\x01")[1:]:
        subject, _, files = commit.partition("\x02")
        pr = re.search(r"\(#(\d+)\)\s*$", subject)
        area = areas.get(int(pr[1])) if pr else None
        for line in files.strip().splitlines():
            status, *paths = line.split("\t")
            current = now.get(paths[-1], paths[-1])
            if status.startswith("R"):
                now[paths[0]] = current
            if area and current.endswith(".lean"):
                out[current.removesuffix(".lean").replace("/", ".")].add(area)
    return out


def build(decls, roadmaps: dict[str, set[str]], top: int) -> dict:
    lib = Library(decls, contract(decls))
    ranked, twins = lib.ranked(), lib.twins()
    short = lambda n: n.removeprefix(LIB)
    leads = []
    for rank, (score, a, b) in enumerate(ranked[:top], 1):
        bridges = []
        for x, y in ((a, b), (b, a)):
            for t in sorted(twins[x], key=lambda t: (-twins[x][t], t)):
                both = lib.stated[t] & lib.stated[y]
                if both:
                    bridges.append({"twin": t, "of": x, "with": y,
                                    "cosine": round(twins[x][t], 2), "theorem": min(both)})
        ma, mb = decls[a]["mod"], decls[b]["mod"]
        shared = lib.partners[a] & lib.partners[b]
        via = sorted(shared, key=lambda c: (len(lib.partners[c]), c))[:VIA]
        leads.append({
            "rank": rank, "score": round(score, 3), "a": short(a), "b": short(b),
            "modules": [ma, mb],
            "cross_area": ma.split(".")[:3] != mb.split(".")[:3],
            "shared": len(shared), "via": [short(c) for c in via],
            "names": [a, b],
            "evidence": [{"partner": c, "theorems": [min(lib.stated[x] & lib.stated[c])
                                                     for x in (a, b)]} for c in via],
            "linked": bool(lib.near[a] & lib.near[b] or lib.proof[a] & lib.proof[b]),
            "twin_bridges": bridges,
            "roadmaps": sorted(roadmaps.get(ma, set()) & roadmaps.get(mb, set())),
        })
    return {"definitions": len(lib.units), "pairs_with_shared_partner": len(ranked), "leads": leads}


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("graph", type=pathlib.Path)
    ap.add_argument("--out", type=pathlib.Path, required=True)
    ap.add_argument("--root", type=pathlib.Path, default=pathlib.Path("."))
    ap.add_argument("--pr-data", type=pathlib.Path,
                    help="pull-request snapshot of pr_stats_graphs.py; adds `roadmaps`")
    ap.add_argument("--top", type=int, default=2000)
    args = ap.parse_args(argv)
    with args.graph.open(encoding="utf-8") as f:
        decls = load(f)
    roadmaps = {}
    if args.pr_data:
        areas = {pr["number"]: area for pr in load_prs(args.pr_data)[0] if (area := area_of(pr))}
        roadmaps = roadmaps_by_module(read_log(args.root), areas)
    data = build(decls, roadmaps, args.top)
    if not data["leads"]:
        raise SystemExit("decl_leads: no leads; the graph is empty or from an older extractor")
    data = {"generated_at": dt.datetime.now(dt.timezone.utc).isoformat(timespec="seconds"),
            "library_commit": git_head(args.root), **data}
    args.out.write_text(json.dumps(data, ensure_ascii=False, separators=(",", ":")),
                        encoding="utf-8")
    open_ = [r for r in data["leads"] if not r["linked"] and not r["twin_bridges"]]
    print(f"{args.out}: {data['definitions']} definitions, {len(data['leads'])} leads, "
          f"{len(open_)} not already linked or bridged through a twin, "
          f"{sum(bool(r['roadmaps']) for r in open_)} of those with a roadmap in common")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
