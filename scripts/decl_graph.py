#!/usr/bin/env python3
"""The declaration graph of the library in the form the site publishes, `decl-graph.json`.

Input is the JSON-lines graph `scripts/DeclGraph.lean` writes from the compiled library. The module
graph page (`web/static_files/module-graph.html`) loads the output and analyses it in the browser
(`web/static_files/decl-graph.js`).

Compiler-generated declarations are left out, and a reference to one is replaced by what it refers
to, as in `decl_leads.py`. Private declarations stay, because many of the library's examples are
private; `example` blocks are not in the compiled library, so they are not here either.

Every declaration is a number, its position in `names`:

* `names`: the project's declarations, then the upstream constants they mention. A private
  declaration is listed under the name its file gives it.
* `modules`, `module`: the module names, and for each entry of `names` the index of its module.
* `kinds`, `kind`: the kinds (`theorem`, `def`, ...), and the index of each project declaration's.
* `result`: per project declaration, whether it returns a `"type"`, a `"prop"` or a `"term"`, as an
  index into `results`.
* `fields`, `private`: the project declarations that are structure projections, or private.
* `statement`, `proof`: per project declaration, what its statement mentions, and what only its body
  or proof does.
* `assumes`, `concludes`: per project declaration, the project declarations that head one of its
  hypotheses or arguments, and those its conclusion mentions.

Pure stdlib, like the other generators, so CI needs no pip install.

Usage: decl_graph.py decl-graph.jsonl --out decl-graph.json [--root REPO]
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import pathlib
import re

from decl_leads import AUTO, contract, load
from roadmap_progress import git_head

RESULTS = ["term", "type", "prop"]
PRIVATE = re.compile(r"^_private\..*?\.0\.")


def build(lines) -> dict:
    lines = list(lines)
    upstream = {r["name"]: r["mod"] for r in map(json.loads, lines) if r.get("upstream")}
    decls = load(lines)
    for n, d in decls.items():
        if d["private"] and not AUTO.search(n):
            d["auto"] = False
    graph = contract(decls)
    own = sorted(graph)
    mentioned = set().union(*(ty | val for ty, val in graph.values())) - set(own)
    names = own + sorted(mentioned)
    index = {n: i for i, n in enumerate(names)}
    mods = [decls[n]["mod"] if n in decls else upstream.get(n, "") for n in names]
    modules, kinds = sorted(set(mods)), sorted({decls[n]["kind"] for n in own})
    module_index = {m: i for i, m in enumerate(modules)}
    refs = lambda xs: sorted(index[x] for x in xs)
    return {
        "names": [PRIVATE.sub("", n) for n in names],
        "modules": modules, "module": [module_index[m] for m in mods],
        "kinds": kinds, "kind": [kinds.index(decls[n]["kind"]) for n in own],
        "results": RESULTS, "result": [RESULTS.index(decls[n]["res"]) for n in own],
        "fields": [i for i, n in enumerate(own) if decls[n]["proj"]],
        "private": [i for i, n in enumerate(own) if decls[n]["private"]],
        "statement": [refs(graph[n][0]) for n in own],
        "proof": [refs(graph[n][1]) for n in own],
        "assumes": [refs(set(decls[n]["assumes"]) & graph.keys()) for n in own],
        "concludes": [refs(set(decls[n]["concludes"]) & graph.keys()) for n in own],
    }


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("graph", type=pathlib.Path)
    ap.add_argument("--out", type=pathlib.Path, required=True)
    ap.add_argument("--root", type=pathlib.Path, default=pathlib.Path("."),
                    help="the checkout whose commit is recorded as `library_commit`")
    args = ap.parse_args(argv)
    with args.graph.open(encoding="utf-8") as f:
        data = build(f)
    if not data["kind"]:
        raise SystemExit("decl_graph: no declarations; the graph is empty")
    data = {"generated_at": dt.datetime.now(dt.timezone.utc).isoformat(timespec="seconds"),
            "library_commit": git_head(args.root), **data}
    args.out.write_text(json.dumps(data, ensure_ascii=False, separators=(",", ":")),
                        encoding="utf-8")
    print(f"{args.out}: {len(data['kind'])} declarations, "
          f"{len(data['names']) - len(data['kind'])} upstream constants, "
          f"{args.out.stat().st_size / 1e6:.1f} MB")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
