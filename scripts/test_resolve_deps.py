#!/usr/bin/env python3
"""Unit tests for scripts/resolve_deps.py.

Run with: python3 scripts/test_resolve_deps.py

No network: synthetic commit graphs answer the same questions `gh api` would, and one real
recording (resolve_deps_fixtures/2026-10-03.json, made with `--record`) replays the upstream
state on the day the resolver was written: Physlib on mathlib's v4.34.1 tag, TauCeti already
on Lean v4.35.0-rc3, and main on v4.34.0.
"""

import contextlib
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import resolve_deps as rd  # noqa: E402

FIXTURES = Path(__file__).resolve().parent / "resolve_deps_fixtures"
ML, PL, TC = "leanprover-community/mathlib4", "example/Physlib", "example/TauCeti"
REQUIRES = [("Physlib", PL, "master"), ("TauCeti", TC, "main"), ("mathlib", ML, "master")]


def lean(v):
    return f"leanprover/lean4:{v}"


class Graph:
    """A tiny stand-in for GitHub: per repository, commits with one parent, a date and files."""

    def __init__(self):
        self.repos = {}
        self.tags = {}
        self.cached = None
        self.uncached = set()  # mathlib commits whose cache is not published
        self.too_slow = set()  # (repo, base, head) that GitHub refuses to compare (HTTP 422)
        self.clock = 0

    def commit(self, repo, sha, parent=None, branch=None, **files):
        r = self.repos.setdefault(repo, {"commits": {}, "branches": {}})
        inherited = dict(r["commits"][parent]["files"]) if parent else {}
        names = {"manifest": "lake-manifest.json", "lake_manifest": "lake-manifest.json",
                 "lean_toolchain": "lean-toolchain"}
        inherited.update({names[k]: v for k, v in files.items()})
        self.clock += 1
        r["commits"][sha] = {"parent": parent, "date": f"2026-09-{self.clock:02d}T00:00:00Z",
                             "files": inherited}
        if branch:
            r["branches"][branch] = sha
        return sha

    def ancestors(self, repo, sha):
        out, commits = [], self.repos[repo]["commits"]
        while sha:
            out.append(sha)
            sha = commits[sha]["parent"]
        return out

    # the source interface
    def tip(self, repo, branch):
        return self.repos[repo]["branches"][branch]

    def date(self, repo, sha):
        return self.repos[repo]["commits"][sha]["date"]

    def parent(self, repo, sha):
        return self.repos[repo]["commits"][sha]["parent"]

    def file(self, repo, sha, path):
        return self.repos[repo]["commits"][sha]["files"][path]

    def compare(self, repo, base, head):
        if (repo, base, head) in self.too_slow:
            return list(rd.UNKNOWN)
        branches = self.repos[repo]["branches"]  # like GitHub, a branch name stands for its tip
        base, head = branches.get(base, base), branches.get(head, head)
        a, b = set(self.ancestors(repo, head)), set(self.ancestors(repo, base))
        ahead, behind = len(a - b), len(b - a)
        status = ("identical" if not ahead and not behind else "ahead" if not behind
                  else "behind" if not ahead else "diverged")
        return [status, ahead, behind]

    def boundaries(self, repo, branch, base):
        chain = self.ancestors(repo, self.tip(repo, branch))
        chain = chain[:chain.index(base)] if base in chain else chain
        commits = self.repos[repo]["commits"]

        def pins(sha):
            f = commits[sha]["files"]
            return f.get("lean-toolchain"), f.get("lake-manifest.json")
        return [s for s in chain if commits[s]["parent"] and pins(s) != pins(commits[s]["parent"])]

    def cached_master_tip(self, repo):
        return self.cached

    def cache_published(self, repo, sha, tag):
        return sha not in self.uncached

    def release_tags(self, repo):
        return dict(self.tags)


def manifest(mathlib_rev):
    return json.dumps({"packages": [{"name": "mathlib", "rev": mathlib_rev}]})


def resolve(g, pins, toolchain, exclude=(), cross_line=()):
    return rd.Resolver(g, REQUIRES, pins, toolchain, cross_line).resolve(exclude)


def mathlib_line(g):
    """m0 -> m1 -> m2 (v4.34.0) -> m3 (v4.35.0-rc1) on master; s1 = v4.34.1, off m0 on stable.

    As on mathlib: the patch release diverges from master, so it is not a descendant of m1."""
    g.commit(ML, "m0", lean_toolchain=lean("v4.34.0"))
    g.commit(ML, "m1", "m0")
    g.commit(ML, "m2", "m1")
    g.commit(ML, "m3", "m2", branch="master", lean_toolchain=lean("v4.35.0-rc1"))
    g.commit(ML, "s1", "m0", branch="stable", lean_toolchain=lean("v4.34.1"))
    g.tags = {"s1": "v4.34.1"}
    g.cached = "m3"


def physlib_behind_a_line(g):
    """Physlib stays on the 4.34 line (p1 on m1; p2 on the v4.34.1 tag), TauCeti pins m3 on 4.35."""
    mathlib_line(g)
    g.commit(PL, "p1", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
    g.commit(PL, "p2", "p1", branch="master", lake_manifest=manifest("s1"), lean_toolchain=lean("v4.34.1"))
    g.commit(TC, "t1", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
    g.commit(TC, "t2", "t1", branch="main", lake_manifest=manifest("m3"), lean_toolchain=lean("v4.35.0-rc1"))
    return {"mathlib": "m1", "Physlib": "p1", "TauCeti": "t1"}


class CrossLine(unittest.TestCase):
    def test_off_by_default(self):
        g = Graph()
        r = resolve(g, physlib_behind_a_line(g), lean("v4.34.0"))
        self.assertEqual(r["pins"]["mathlib"]["rev"], "s1")
        self.assertNotIn("cross", {p["fit"] for p in r["pins"].values()})

    def test_a_named_dependency_may_cross_to_a_newer_line(self):
        # p2 pins the v4.34.1 tag, which diverged from master, so only p1 (on m1, an ancestor of m3)
        # can cross; TauCeti's exact pin of m3 is what makes m3 the choice.
        g = Graph()
        r = resolve(g, physlib_behind_a_line(g), lean("v4.34.0"), cross_line=["Physlib"])
        self.assertEqual({n: (p["rev"], p["fit"]) for n, p in r["pins"].items()},
                         {"mathlib": ("m3", "descendant"), "Physlib": ("p1", "cross"), "TauCeti": ("t2", "exact")})
        self.assertEqual(r["toolchain"]["chosen"], lean("v4.35.0-rc1"))

    def test_only_the_named_dependency_crosses(self):
        g = Graph()
        r = resolve(g, physlib_behind_a_line(g), lean("v4.34.0"), cross_line=["TauCeti"])
        self.assertEqual(r["pins"]["mathlib"]["rev"], "s1")

    def test_a_failed_cross_pin_blocks_its_line_not_just_its_set(self):
        # m2 is on the 4.34 line, so only m3 is a cross candidate; add m4 on 4.35 to show the block
        # carries over to a different set on the same line.
        g = Graph()
        pins = physlib_behind_a_line(g)
        g.commit(ML, "m4", "m3", branch="master")
        g.cached = "m4"
        first = resolve(g, pins, lean("v4.34.0"), cross_line=["Physlib"])
        failed = {n: p["rev"] for n, p in first["pins"].items()}
        r = resolve(g, pins, lean("v4.34.0"), exclude=[failed], cross_line=["Physlib"])
        self.assertEqual(r["pins"]["mathlib"]["rev"], "s1")
        blocked = {b["mathlib"]: [x["dependency"] for x in b["blockers"]] for b in r["blocked"]}
        self.assertEqual(blocked[failed["mathlib"]], ["*"])
        other = "m4" if failed["mathlib"] == "m3" else "m3"
        self.assertEqual(blocked[other], ["Physlib"])


class Toolchains(unittest.TestCase):
    # parsing and ordering are lean_versions', tested in test_lean_versions.py
    def test_rcs_share_the_line(self):
        self.assertEqual(rd.line_of(rd.parse_toolchain(lean("v4.35.0-rc3"))), (4, 35))


class Resolution(unittest.TestCase):
    def test_everything_moves_when_everything_agrees(self):
        g = Graph()
        mathlib_line(g)
        g.commit(PL, "p1", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        g.commit(PL, "p2", "p1", branch="master", lake_manifest=manifest("m3"), lean_toolchain=lean("v4.35.0-rc1"))
        g.commit(TC, "t1", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        g.commit(TC, "t2", "t1", branch="main", lake_manifest=manifest("m3"), lean_toolchain=lean("v4.35.0-rc1"))
        r = resolve(g, {"mathlib": "m1", "Physlib": "p1", "TauCeti": "t1"}, lean("v4.34.0"))
        self.assertEqual({n: p["rev"] for n, p in r["pins"].items()},
                         {"mathlib": "m3", "Physlib": "p2", "TauCeti": "t2"})
        self.assertEqual(r["toolchain"]["chosen"], lean("v4.35.0-rc1"))
        self.assertEqual(r["holds"], [])
        self.assertTrue(r["changed"])

    def test_slow_dependency_holds_mathlib_and_the_fast_one_waits(self):
        # Physlib stays on the 4.34 line (the release tag); TauCeti races ahead to 4.35.
        g = Graph()
        mathlib_line(g)
        g.commit(PL, "p1", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        g.commit(PL, "p2", "p1", branch="master", lake_manifest=manifest("s1"), lean_toolchain=lean("v4.34.1"))
        g.commit(TC, "t1", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        g.commit(TC, "t2", "t1")  # an ordinary commit, same pins: the newest one that fits
        g.commit(TC, "t3", "t2", branch="main", lake_manifest=manifest("m3"), lean_toolchain=lean("v4.35.0-rc1"))
        r = resolve(g, {"mathlib": "m1", "Physlib": "p1", "TauCeti": "t1"}, lean("v4.34.0"))
        self.assertEqual({n: (p["rev"], p["fit"]) for n, p in r["pins"].items()},
                         {"mathlib": ("s1", "release"), "Physlib": ("p2", "exact"), "TauCeti": ("t2", "near")})
        held = {h["pin"]: h for h in r["holds"]}
        self.assertEqual(held["mathlib"]["held_by"], ["Physlib"])
        self.assertIn("v4.35.0-rc1", held["TauCeti"]["text"])

    def test_which_dependency_leads_is_not_hard_coded(self):
        # Same story with the roles swapped: now TauCeti is the slow one.
        g = Graph()
        mathlib_line(g)
        g.commit(TC, "t1", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        g.commit(TC, "t2", "t1", branch="main", lake_manifest=manifest("s1"), lean_toolchain=lean("v4.34.1"))
        g.commit(PL, "p1", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        g.commit(PL, "p2", "p1", branch="master", lake_manifest=manifest("m3"), lean_toolchain=lean("v4.35.0-rc1"))
        r = resolve(g, {"mathlib": "m1", "Physlib": "p1", "TauCeti": "t1"}, lean("v4.34.0"))
        self.assertEqual(r["pins"]["mathlib"]["rev"], "s1")
        self.assertEqual({h["pin"]: h["held_by"] for h in r["holds"]}["mathlib"], ["TauCeti"])

    def test_dependencies_never_move_backward(self):
        # TauCeti's pin is already past the 4.34 line, as on 2026-10-03: it stays, carried. A
        # carried pin is deliberately not checked against M (main builds it today), so a 4.35
        # pin rides along with mathlib's 4.34.1 tag.
        g = Graph()
        mathlib_line(g)
        g.commit(PL, "p1", branch="master", manifest=manifest("s1"), lean_toolchain=lean("v4.34.1"))
        g.commit(TC, "t1", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        g.commit(TC, "t2", "t1", branch="main", lake_manifest=manifest("m3"), lean_toolchain=lean("v4.35.0-rc1"))
        r = resolve(g, {"mathlib": "m1", "Physlib": "p1", "TauCeti": "t2"}, lean("v4.34.0"))
        self.assertEqual((r["pins"]["TauCeti"]["rev"], r["pins"]["TauCeti"]["fit"]), ("t2", "carried"))
        self.assertEqual(r["pins"]["mathlib"]["rev"], "s1")

    def test_carrying_is_only_allowed_within_the_current_line(self):
        # Physlib has nothing on 4.35, so mathlib may not cross to 4.35 by carrying it.
        g = Graph()
        mathlib_line(g)
        g.commit(PL, "p1", branch="master", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        g.commit(TC, "t1", branch="main", manifest=manifest("m3"), lean_toolchain=lean("v4.35.0-rc1"))
        r = resolve(g, {"mathlib": "m1", "Physlib": "p1", "TauCeti": "t1"}, lean("v4.34.0"))
        self.assertEqual(r["pins"]["mathlib"]["rev"], "m1")
        self.assertEqual(r["pins"]["TauCeti"]["fit"], "carried")
        blocked = {b["mathlib"]: [x["dependency"] for x in b["blockers"]] for b in r["blocked"]}
        self.assertEqual(blocked["m3"], ["Physlib"])

    def test_nothing_newer_means_unchanged_and_no_alarm(self):
        g = Graph()
        g.commit(ML, "m1", branch="master", lean_toolchain=lean("v4.34.0"))
        g.cached = "m1"
        g.commit(PL, "p1", branch="master", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        g.commit(TC, "t1", branch="main", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        r = resolve(g, {"mathlib": "m1", "Physlib": "p1", "TauCeti": "t1"}, lean("v4.34.0"))
        self.assertFalse(r["changed"])
        self.assertEqual(r["holds"], [])
        self.assertIn("already on the newest compatible set", rd.summary(r))

    def test_mathlib_never_moves_backward(self):
        # A dependency pinning an older mathlib does not drag the pin back.
        g = Graph()
        mathlib_line(g)
        g.commit(PL, "p1", branch="master", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        g.commit(TC, "t1", branch="main", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        r = resolve(g, {"mathlib": "m2", "Physlib": "p1", "TauCeti": "t1"}, lean("v4.34.0"))
        self.assertNotIn("m1", [f["mathlib"] for f in r["feasible"]])

    def test_an_excluded_set_yields_the_next_one(self):
        g = Graph()
        mathlib_line(g)
        g.commit(PL, "p1", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        g.commit(PL, "p2", "p1", branch="master", lake_manifest=manifest("m2"))
        g.commit(TC, "t1", branch="main", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        pins = {"mathlib": "m1", "Physlib": "p1", "TauCeti": "t1"}
        first = resolve(g, pins, lean("v4.34.0"))
        self.assertEqual(first["pins"]["mathlib"]["rev"], "m2")
        bad = {n: p["rev"] for n, p in first["pins"].items()}
        second = resolve(g, pins, lean("v4.34.0"), exclude=[bad])
        self.assertNotEqual({n: p["rev"] for n, p in second["pins"].items()}, bad)

    def test_mathlib_does_not_pass_every_dependency_on_the_same_toolchain(self):
        # 2026-10-15: Physlib pinned the v4.35.0 tag exactly, TauCeti an older commit, and
        # master moved on (same toolchain) into a refactor Physlib could not build. Both sets
        # are feasible; the one Physlib's CI built wins over the newer master commit.
        g = Graph()
        mathlib_line(g)
        g.commit(ML, "m4", "m3", lean_toolchain=lean("v4.35.0"))
        g.commit(ML, "m5", "m4", branch="master")
        g.tags = {"s1": "v4.34.1", "m4": "v4.35.0"}
        g.cached = "m5"
        g.commit(PL, "p1", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        g.commit(PL, "p2", "p1", branch="master", lake_manifest=manifest("m4"), lean_toolchain=lean("v4.35.0"))
        g.commit(TC, "t1", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        g.commit(TC, "t2", "t1", branch="main", lake_manifest=manifest("m3"), lean_toolchain=lean("v4.35.0-rc1"))
        r = resolve(g, {"mathlib": "m1", "Physlib": "p1", "TauCeti": "t1"}, lean("v4.34.0"))
        self.assertEqual({n: (p["rev"], p["fit"]) for n, p in r["pins"].items()},
                         {"mathlib": ("m4", "descendant"), "Physlib": ("p2", "exact"), "TauCeti": ("t2", "near")})
        # once a dependency has built the newer commit, mathlib follows it
        g.commit(PL, "p3", "p2", branch="master", lake_manifest=manifest("m5"))
        r = resolve(g, {"mathlib": "m1", "Physlib": "p1", "TauCeti": "t1"}, lean("v4.34.0"))
        self.assertEqual({n: p["rev"] for n, p in r["pins"].items()},
                         {"mathlib": "m5", "Physlib": "p3", "TauCeti": "t2"})

    def test_mathlib_hold_quotes_the_newest_blocked_commit(self):
        # Blocked commits are collected cached-tip first, then dependency pins: here the newer
        # m4 comes second, and its reason is the one to report.
        g = Graph()
        mathlib_line(g)
        g.commit(ML, "m4", "m3", branch="master", lean_toolchain=lean("v4.36.0-rc1"))
        g.commit(PL, "p1", branch="master", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        g.commit(TC, "t1", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        g.commit(TC, "t2", "t1", branch="main", lake_manifest=manifest("m4"), lean_toolchain=lean("v4.36.0-rc1"))
        r = resolve(g, {"mathlib": "m1", "Physlib": "p1", "TauCeti": "t1"}, lean("v4.34.0"))
        self.assertEqual([b["mathlib"] for b in r["blocked"]], ["m3", "m4"])
        held = {h["pin"]: h["text"] for h in r["holds"]}
        self.assertIn("v4.36.0-rc1's line", held["mathlib"])
        self.assertNotIn("v4.35.0-rc1's line", held["mathlib"])

    def test_hold_names_the_next_commit_that_pins_something_else(self):
        # t2 is the commit just before t3's boundary, so it pins what t1 does: it explains nothing.
        g = Graph()
        mathlib_line(g)
        g.commit(PL, "p1", branch="master", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        g.commit(TC, "t1", manifest=manifest("m3"), lean_toolchain=lean("v4.35.0-rc1"))
        g.commit(TC, "t2", "t1")
        g.commit(ML, "m4", "m3", lean_toolchain=lean("v4.35.0-rc2"))
        g.commit(TC, "t3", "t2", branch="main", lake_manifest=manifest("m4"), lean_toolchain=lean("v4.35.0-rc2"))
        r = resolve(g, {"mathlib": "m1", "Physlib": "p1", "TauCeti": "t1"}, lean("v4.34.0"))
        self.assertEqual(r["pins"]["TauCeti"]["fit"], "carried")
        held = {h["pin"]: h["text"] for h in r["holds"]}
        self.assertIn("newer commits pin Lean v4.35.0-rc2 and mathlib m4", held["TauCeti"])

    def test_an_uncached_mathlib_is_not_offered(self):
        # Both dependencies pin m2, which fits; but m2's oleans were never published.
        g = Graph()
        mathlib_line(g)
        g.uncached = {"m2"}
        g.commit(PL, "p1", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        g.commit(PL, "p2", "p1", branch="master", lake_manifest=manifest("m2"))
        g.commit(TC, "t1", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        g.commit(TC, "t2", "t1", branch="main", lake_manifest=manifest("m2"))
        r = resolve(g, {"mathlib": "m1", "Physlib": "p1", "TauCeti": "t1"}, lean("v4.34.0"))
        self.assertNotEqual(r["pins"]["mathlib"]["rev"], "m2")
        blocked = {b["mathlib"]: [x["dependency"] for x in b["blockers"]] for b in r["blocked"]}
        self.assertEqual(blocked["m2"], ["cache"])

    def test_a_release_move_counts_the_master_commits_it_leaves_out(self):
        # s1 branches off m0; moving there from m1 leaves m1 out.
        g = Graph()
        mathlib_line(g)
        g.commit(PL, "p1", branch="master", manifest=manifest("s1"), lean_toolchain=lean("v4.34.1"))
        g.commit(TC, "t1", branch="main", manifest=manifest("s1"), lean_toolchain=lean("v4.34.1"))
        r = resolve(g, {"mathlib": "m1", "Physlib": "p1", "TauCeti": "t1"}, lean("v4.34.0"))
        self.assertEqual((r["pins"]["mathlib"]["rev"], r["pins"]["mathlib"]["dropped_commits"]), ("s1", 1))
        self.assertIn("leaves out 1 commit(s)", rd.summary(r))

    def test_from_a_patch_release_back_to_master(self):
        # Pinned at the v4.34.1 tag (stable): master's m3 is no descendant, but its toolchain is
        # newer and it is on master, so it is forward; s1's own commit is left out.
        g = Graph()
        mathlib_line(g)
        g.commit(PL, "p1", branch="master", manifest=manifest("m3"), lean_toolchain=lean("v4.35.0-rc1"))
        g.commit(TC, "t1", branch="main", manifest=manifest("m3"), lean_toolchain=lean("v4.35.0-rc1"))
        r = resolve(g, {"mathlib": "s1", "Physlib": "p1", "TauCeti": "t1"}, lean("v4.34.1"))
        ml = r["pins"]["mathlib"]
        self.assertEqual((ml["rev"], ml["fit"], ml["dropped_commits"]), ("m3", "toolchain", 1))

    def test_an_older_master_commit_is_not_forward_from_a_patch_release(self):
        # m1 is on master too, but on v4.34.0: going there from v4.34.1 would be backward.
        g = Graph()
        mathlib_line(g)
        g.commit(PL, "p1", branch="master", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        g.commit(TC, "t1", branch="main", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        g.cached = None
        r = resolve(g, {"mathlib": "s1", "Physlib": "p1", "TauCeti": "t1"}, lean("v4.34.1"))
        self.assertEqual(r["pins"]["mathlib"]["rev"], "s1")
        self.assertNotIn("m1", [f["mathlib"] for f in r["feasible"]])

    def test_unrecognised_root_toolchain_fails_cleanly(self):
        g = Graph()
        mathlib_line(g)
        with self.assertRaises(RuntimeError):
            rd.Resolver(g, REQUIRES, {"mathlib": "m1"}, "leanprover/lean4:nightly-2026-09-01")

    def test_mathlib_off_master_fails_cleanly(self):
        # the cache signals are master's, so another branch would not mean what it says
        g = Graph()
        mathlib_line(g)
        requires = [r if r[0] != "mathlib" else ("mathlib", ML, "stable") for r in REQUIRES]
        with self.assertRaises(RuntimeError):
            rd.Resolver(g, requires, {"mathlib": "m1"}, lean("v4.34.0"))


FR = "example/PhyslibFrontier"
WITH_FRONTIER = [("Physlib", PL, "master"), ("TauCeti", TC, "main"),
                 ("PhyslibFrontier", FR, "main"), ("mathlib", ML, "master")]


def manifest_with(mathlib_rev, **deps):
    """A manifest pinning mathlib and, by name, other packages (a dependency's own pins)."""
    packages = [{"name": "mathlib", "rev": mathlib_rev}]
    packages += [{"name": name, "rev": rev, "inherited": True} for name, rev in deps.items()]
    return json.dumps({"packages": packages})


def frontier_on_physlib(g):
    """Physlib p1 (m1) -> p2 (m2) -> p3 (m3, exact) -> p4 (m4, whose cache is not published), so the
    set on m3 takes p3. PhyslibFrontier pins Physlib: f1 (m1, p1) -> f2 (m3, p2) -> f3 (m3, p4)."""
    mathlib_line(g)
    g.commit(ML, "m4", "m3", branch="master")
    g.uncached = {"m4"}
    g.commit(PL, "p1", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
    g.commit(PL, "p2", "p1", lake_manifest=manifest("m2"))
    g.commit(PL, "p3", "p2", lake_manifest=manifest("m3"), lean_toolchain=lean("v4.35.0-rc1"))
    g.commit(PL, "p4", "p3", branch="master", lake_manifest=manifest("m4"))
    g.commit(TC, "t1", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
    g.commit(TC, "t2", "t1", branch="main", lake_manifest=manifest("m3"), lean_toolchain=lean("v4.35.0-rc1"))
    g.commit(FR, "f1", manifest=manifest_with("m1", Physlib="p1"), lean_toolchain=lean("v4.34.0"))
    g.commit(FR, "f2", "f1", lake_manifest=manifest_with("m3", Physlib="p2"), lean_toolchain=lean("v4.35.0-rc1"))
    g.commit(FR, "f3", "f2", branch="main", lake_manifest=manifest_with("m3", Physlib="p4"))
    return {"mathlib": "m1", "Physlib": "p1", "TauCeti": "t1", "PhyslibFrontier": "f1"}


class DependencyPins(unittest.TestCase):
    """A dependency that pins another direct dependency (PhyslibFrontier pins Physlib)."""

    def run_on(self, g, pins, requires=WITH_FRONTIER):
        return rd.Resolver(g, requires, pins, lean("v4.34.0")).resolve()

    def test_a_commit_needing_a_newer_pin_than_the_set_has_is_not_taken(self):
        # f3 fits mathlib m3 exactly, but pins Physlib p4, which the chosen Physlib p3 does not include
        g = Graph()
        r = self.run_on(g, frontier_on_physlib(g))
        self.assertEqual({n: (p["rev"], p["fit"]) for n, p in r["pins"].items()},
                         {"mathlib": ("m3", "descendant"), "Physlib": ("p3", "exact"),
                          "TauCeti": ("t2", "exact"), "PhyslibFrontier": ("f2", "exact")})
        self.assertEqual(r["pins"]["PhyslibFrontier"]["requires"], {"Physlib": "p2"})
        self.assertEqual(r["pins"]["Physlib"]["requires"], {})

    def test_the_hold_names_the_dependency_it_waits_for(self):
        g = Graph()
        r = self.run_on(g, frontier_on_physlib(g))
        held = {h["pin"]: h for h in r["holds"]}
        self.assertEqual(held["PhyslibFrontier"]["held_by"], ["Physlib"])
        self.assertIn("newer commits pin Physlib p4, which the chosen Physlib p3 does not include",
                      held["PhyslibFrontier"]["text"])

    def test_a_pairing_newer_than_its_own_pin_is_reported_not_held(self):
        # f2 pins Physlib p2; Lake builds it against the root's p3. Physlib is not held back for it.
        g = Graph()
        r = self.run_on(g, frontier_on_physlib(g))
        self.assertEqual(r["other_pins"], [{"dependency": "PhyslibFrontier", "pins": "Physlib", "own": "p2",
                                            "used": "p3", "status": "ahead", "commits": 1}])
        self.assertIn("PhyslibFrontier pins Physlib p2; it is built against p3, 1 commits newer",
                      rd.summary(r))

    def test_without_a_fitting_commit_off_the_line_it_blocks_mathlib(self):
        # Only f2's successor reaches 4.35, and it needs p4; f1 is on the old line. m3 is blocked
        # by PhyslibFrontier, so mathlib stays on the 4.34 line.
        g = Graph()
        pins = frontier_on_physlib(g)
        g.repos[FR] = {"commits": {}, "branches": {}}
        g.commit(FR, "f1", manifest=manifest_with("m1", Physlib="p1"), lean_toolchain=lean("v4.34.0"))
        g.commit(FR, "f3", "f1", branch="main", lake_manifest=manifest_with("m3", Physlib="p4"),
                 lean_toolchain=lean("v4.35.0-rc1"))
        r = self.run_on(g, pins)
        self.assertEqual(r["toolchain"]["chosen"][:-1], lean("v4.34."))
        blocked = {b["mathlib"]: b["blockers"] for b in r["blocked"]}
        self.assertEqual([b["dependency"] for b in blocked["m3"]], ["PhyslibFrontier"])
        self.assertIn("needs a newer Physlib than p3", blocked["m3"][0]["reason"])
        self.assertIn("PhyslibFrontier", {h["pin"]: h for h in r["holds"]}["mathlib"]["held_by"])

    def test_the_order_of_the_requires_does_not_matter(self):
        # Listed before Physlib, PhyslibFrontier is still resolved after it; the report keeps the
        # lakefile's order.
        g = Graph()
        requires = [WITH_FRONTIER[2], *WITH_FRONTIER[:2], WITH_FRONTIER[3]]
        r = self.run_on(g, frontier_on_physlib(g), requires)
        self.assertEqual(r["pins"]["PhyslibFrontier"]["rev"], "f2")
        self.assertEqual(list(r["pins"]), ["mathlib", "PhyslibFrontier", "Physlib", "TauCeti"])

    def test_a_carried_pin_is_not_checked_and_its_pairing_is_shown_as_is(self):
        # Main already pins f3 (on p4) with Physlib p3: nothing newer fits, so f3 is carried on the
        # current line unchecked, and the report says p3 does not include p4 rather than "newer".
        g = Graph()
        frontier_on_physlib(g)
        pins = {"mathlib": "m3", "Physlib": "p3", "TauCeti": "t2", "PhyslibFrontier": "f3"}
        r = rd.Resolver(g, WITH_FRONTIER, pins, lean("v4.35.0-rc1")).resolve()
        self.assertEqual((r["pins"]["PhyslibFrontier"]["rev"], r["pins"]["PhyslibFrontier"]["fit"]),
                         ("f3", "carried"))
        self.assertEqual([(n["own"], n["used"], n["status"]) for n in r["other_pins"]], [("p4", "p3", "behind")])
        self.assertIn("it is built against p3, which does not include it (behind)", rd.summary(r))

    def test_an_unknown_comparison_is_not_met(self):
        g = Graph()
        pins = frontier_on_physlib(g)
        g.too_slow.add((PL, "p2", "p3"))
        r = self.run_on(g, pins)
        self.assertIn(f"{PL} p2...p3", r["unknown_compares"])
        self.assertNotEqual(r["pins"]["PhyslibFrontier"]["rev"], "f2")

    def test_dependencies_that_pin_each_other_in_a_cycle_fail_cleanly(self):
        g = Graph()
        pins = frontier_on_physlib(g)
        g.commit(PL, "p5", "p4", branch="master", lake_manifest=manifest_with("m4", PhyslibFrontier="f1"))
        with self.assertRaisesRegex(RuntimeError, "cycle"):
            self.run_on(g, pins)

    def test_a_manifest_pin_of_a_package_the_root_does_not_require_is_ignored(self):
        text = manifest_with("m1", Physlib="p1", batteries="b1")
        self.assertEqual(rd.pins_of(text, {"Physlib", "TauCeti"}), {"Physlib": "p1"})


class RewrittenBranch(unittest.TestCase):
    """A dependency whose branch no longer contains its pin: nothing on it is a forward move, which the
    bump guard would refuse (bump_moves.dependency_move), so the resolver offers none and says why."""

    def graph(self):
        g = Graph()
        mathlib_line(g)
        g.commit(PL, "p0", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))  # the pin
        # the branch was rewritten: its history (p3 <- p2 <- p1) no longer contains p0
        g.commit(PL, "p1", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        g.commit(PL, "p2", "p1", lake_manifest=manifest("m3"), lean_toolchain=lean("v4.35.0-rc1"))
        g.commit(PL, "p3", "p2", branch="master", lake_manifest=manifest("m3"), lean_toolchain=lean("v4.35.0-rc1"))
        g.commit(TC, "t1", branch="main", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        return g

    def test_candidates_that_do_not_descend_from_the_pin_are_left_out_and_noted(self):
        g = self.graph()
        r = rd.Resolver(g, REQUIRES, {"mathlib": "m1", "Physlib": "p0", "TauCeti": "t1"}, lean("v4.34.0"))
        self.assertEqual([c["rev"] for c in r.candidates("Physlib", PL, "master")], ["p0"])  # only the pin
        self.assertEqual(r.not_forward["Physlib"], ["p3", "p1"])  # the tip, then the parent of the boundary p2

    def test_an_ordinary_history_drops_nothing(self):
        g = Graph()
        mathlib_line(g)
        g.commit(PL, "p1", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        g.commit(PL, "p2", "p1", branch="master", lake_manifest=manifest("m3"), lean_toolchain=lean("v4.35.0-rc1"))
        r = rd.Resolver(g, REQUIRES, {"mathlib": "m1", "Physlib": "p1"}, lean("v4.34.0"))
        self.assertEqual([c["rev"] for c in r.candidates("Physlib", PL, "master")], ["p2", "p1"])
        self.assertEqual(r.not_forward["Physlib"], [])

    def test_the_report_names_the_rewritten_branch_and_keeps_the_true_tip(self):
        r = resolve(self.graph(), {"mathlib": "m1", "Physlib": "p0", "TauCeti": "t1"}, lean("v4.34.0"))
        physlib = r["pins"]["Physlib"]
        self.assertEqual((physlib["rev"], physlib["tip"]), ("p0", "p3"))  # held at the pin, not "at tip"
        self.assertEqual(physlib["not_forward"], ["p3", "p1"])
        held = [h for h in r["holds"] if h["pin"] == "Physlib"]
        self.assertEqual(len(held), 1)  # nothing newer is on offer, so no second, misleading "held by mathlib"
        self.assertEqual(held[0]["held_by"], ["Physlib"])
        for words in ("2 commit(s) on master do not descend from its pin p0", "rewritten", "not offered"):
            self.assertIn(words, held[0]["text"])

    def test_an_ordinary_run_reports_no_such_hold(self):
        g = Graph()
        mathlib_line(g)
        g.commit(PL, "p1", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        g.commit(PL, "p2", "p1", branch="master", lake_manifest=manifest("m3"), lean_toolchain=lean("v4.35.0-rc1"))
        g.commit(TC, "t1", branch="main", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        r = resolve(g, {"mathlib": "m1", "Physlib": "p1", "TauCeti": "t1"}, lean("v4.34.0"))
        self.assertFalse(any("not_forward" in p for p in r["pins"].values()))
        self.assertFalse(any("rewritten" in h["text"] for h in r["holds"]))


class UnknownComparison(unittest.TestCase):
    """GitHub sometimes refuses a comparison (HTTP 422, "this diff is taking too long to generate").
    The resolver skips what needed it, reports it, and still answers."""

    def graph(self):
        g = Graph()
        mathlib_line(g)
        g.commit(PL, "p1", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        g.commit(PL, "p2", "p1", branch="master", lake_manifest=manifest("m2"))
        g.commit(TC, "t1", branch="main", manifest=manifest("m1"), lean_toolchain=lean("v4.34.0"))
        return g

    def pins(self):
        return {"mathlib": "m1", "Physlib": "p1", "TauCeti": "t1"}

    def test_a_mathlib_candidate_that_cannot_be_compared_is_skipped_and_reported(self):
        g = self.graph()
        g.too_slow.add((ML, "m1", "m2"))
        r = resolve(g, self.pins(), lean("v4.34.0"))
        self.assertEqual(r["pins"]["mathlib"]["rev"], "m1")
        self.assertEqual(r["pins"]["Physlib"]["rev"], "p1")
        self.assertIn(f"{ML} m1...m2", r["unknown_compares"])
        self.assertIn("Not compared", rd.summary(r))

    def test_a_dependency_candidate_that_cannot_be_compared_is_not_called_rewritten(self):
        g = self.graph()
        g.too_slow.add((PL, "p1", "p2"))
        r = resolve(g, self.pins(), lean("v4.34.0"))
        self.assertEqual(r["pins"]["Physlib"]["rev"], "p1")
        self.assertNotIn("not_forward", r["pins"]["Physlib"])
        self.assertIn(f"{PL} p1...p2", r["unknown_compares"])

    def test_an_unknown_lag_is_shown_as_unknown(self):
        g = self.graph()
        g.too_slow.add((ML, "m1", "m2"))
        g.too_slow.add((ML, "m1", "m3"))  # the lag behind the cached tip
        r = resolve(g, self.pins(), lean("v4.34.0"))
        self.assertIsNone(r["pins"]["mathlib"]["commits_behind_tip"])
        self.assertIn("? commits", rd.summary(r))
        self.assertTrue(any("an unknown number of commits" in h["text"] for h in r["holds"]))

    def test_github_answers_unknown_only_for_a_422(self):
        def failing(message):
            def fake_gh(path, jq=None, paginate=False):
                raise RuntimeError(f"gh api {path} failed: {message}")
            return fake_gh
        saved = rd.gh
        try:
            rd.gh = failing("gh: Server Error: Sorry, this diff is taking too long to generate. (HTTP 422)")
            self.assertEqual(rd.GitHub().compare(ML, "a", "b"), rd.UNKNOWN)
            rd.gh = failing("gh: Not Found (HTTP 404)")
            with self.assertRaises(RuntimeError):
                rd.GitHub().compare(ML, "a", "b")
            def limited(path, jq=None, paginate=False):
                raise rd.RateLimited("rate limited (HTTP 422)")
            rd.gh = limited
            with self.assertRaises(rd.RateLimited):
                rd.GitHub().compare(ML, "a", "b")
        finally:
            rd.gh = saved


class ForwardMoves(unittest.TestCase):
    """What Resolver.forward offers must be what check-bump.sh accepts (test_check_bump.py)."""

    def forward(self, tag):
        g = Graph()
        mathlib_line(g)
        # r1 is a patch release cut after the pin m1, off master: it descends from m1 but m3 does not
        g.commit(ML, "r1", "m2", branch="stable", lean_toolchain=lean("v4.34.1"))
        g.tags = {"r1": tag} if tag else {}
        return rd.Resolver(g, REQUIRES, {"mathlib": "m1"}, lean("v4.34.0")).forward("r1")

    def test_a_release_descending_from_the_pin_off_master_is_a_release(self):
        self.assertEqual(self.forward("v4.34.1"), "release")

    def test_a_descendant_off_master_that_is_not_a_release_is_not_offered(self):
        self.assertIsNone(self.forward(None))

    def test_a_descendant_on_master_is_still_a_descendant(self):
        g = Graph()
        mathlib_line(g)
        self.assertEqual(rd.Resolver(g, REQUIRES, {"mathlib": "m1"}, lean("v4.34.0")).forward("m2"), "descendant")


class TrustedTags(unittest.TestCase):
    """The tags the resolver offers are the ones the guard trusts, read through the same function."""

    def tags_of(self, listing):
        refs = "\n".join(f"refs/tags/{name}\t{sha}\tcommit" for name, sha in listing)
        saved, rd.gh = rd.gh, lambda path, jq=None, paginate=False: refs
        try:
            return rd.GitHub().release_tags(ML)
        finally:
            rd.gh = saved

    def test_a_v4_release_tag_is_offered(self):
        self.assertEqual(self.tags_of([("v4.34.1", "s1")]), {"s1": "v4.34.1"})

    def test_a_tag_the_guard_would_refuse_is_not(self):
        # check-bump.sh accepts only mathlib's `v4.*` tags, so the resolver must not propose another
        self.assertEqual(self.tags_of([("v5.0.1", "s1"), ("v4.34.0", "m2")]), {"m2": "v4.34.0"})

    def test_a_commit_with_two_tags_is_offered_under_the_final_release(self):
        # the guard looks a cache up under this tag too, and the listing is lexicographic (rc1 < 4.35.0)
        self.assertEqual(self.tags_of([("v4.35.0", "x"), ("v4.35.0-rc1", "x")]), {"x": "v4.35.0"})
        self.assertEqual(self.tags_of([("v4.35.0-rc1", "x"), ("v4.35.0", "x")]), {"x": "v4.35.0"})


class GitHubCacheQuestion(unittest.TestCase):
    """The real GitHub class, over a fake `gh api`: the release-tag cache check shares the resolver's
    memoised compare instead of asking the same question again."""

    def test_forward_and_cache_published_ask_master_membership_once(self):
        calls = []

        def fake_gh(path, jq=None, paginate=False):
            calls.append(path)
            if "/compare/" in path:
                return json.dumps(["diverged", 1, 1]) if jq and "@json" in jq else "diverged"
            return "[]"
        saved, rd.gh = rd.gh, fake_gh
        try:
            src = rd.GitHub()
            src.compare(ML, "tag-sha", "master")        # what Resolver.forward asks
            self.assertFalse(src.cache_published(ML, "tag-sha", "v4.34.1"))
        finally:
            rd.gh = saved
        self.assertEqual(sum("/compare/" in c for c in calls), 1, calls)

    def test_cached_master_tip_is_the_shared_listing(self):
        saved, rd.gh = rd.gh, lambda path, jq=None, paginate=False: "abc\n" if "branch=master" in path else ""
        try:
            self.assertEqual(rd.GitHub().cached_master_tip(ML), "abc")
        finally:
            rd.gh = saved


class RealRecording(unittest.TestCase):
    """The upstream state of 2026-10-03, replayed against main's pins of that day."""

    PINS = {"mathlib": "db1c5741da0acf96c97584de6ccf0e3bfbc0ae99",
            "Physlib": "35d1bb4313be7127a39cd6cf29f02b758b9461b9",
            "TauCeti": "a1fff14d3219e392c7e25b0114bf5a24ba1e37bc"}
    REQUIRES = [("Physlib", "leanprover-community/physlib", "master"),
                ("TauCeti", "TauCetiProject/TauCeti", "main"),
                ("mathlib", "leanprover-community/mathlib4", "master")]

    def setUp(self):
        src = rd.Replay(json.loads((FIXTURES / "2026-10-03.json").read_text()))
        self.r = rd.Resolver(src, self.REQUIRES, self.PINS, lean("v4.34.0")).resolve()

    def test_chosen_set(self):
        self.assertEqual({n: (p["rev"][:7], p["fit"]) for n, p in self.r["pins"].items()},
                         {"mathlib": ("d13f23b", "release"),
                          "Physlib": ("d86d07d", "exact"),
                          "TauCeti": ("a1fff14", "carried")})
        self.assertEqual(self.r["toolchain"]["chosen"], lean("v4.34.1"))

    def test_nothing_in_the_real_history_is_left_out(self):
        self.assertFalse(any("not_forward" in p for p in self.r["pins"].values()))
        self.assertFalse(any("rewritten" in h["text"] for h in self.r["holds"]))

    def test_physlib_is_what_holds_mathlib(self):
        held = {h["pin"]: h["held_by"] for h in self.r["holds"]}
        self.assertEqual(held, {"mathlib": ["Physlib"], "TauCeti": ["mathlib"]})

    def test_the_release_move_leaves_out_one_master_commit(self):
        # db1c574 is v4.34.0 plus #43805; the v4.34.1 tag is v4.34.0 plus the toolchain bump.
        self.assertEqual(self.r["pins"]["mathlib"]["dropped_commits"], 1)

    def test_tauceti_hold_names_a_real_change(self):
        # c60a71f, just before the first boundary, pins mathlib 5e0c4e5 like a1fff14 itself;
        # the next commit that pins something else is 81acd31, on mathlib d870b90.
        text = {h["pin"]: h["text"] for h in self.r["holds"]}["TauCeti"]
        self.assertIn("newer commits pin Lean v4.35.0-rc3 and mathlib d870b90", text)

    def test_out_writes_the_json_result_for_the_writer(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lakefile.toml").write_text((Path(__file__).resolve().parents[1] / "lakefile.toml").read_text())
            (root / "lean-toolchain").write_text(lean("v4.34.0") + "\n")
            packages = [{"name": n, "rev": rev, "inherited": False} for n, rev in self.PINS.items()]
            (root / "lake-manifest.json").write_text(json.dumps({"packages": packages}))
            out = root / "resolved.json"
            with open(os.devnull, "w") as devnull, contextlib.redirect_stdout(devnull):
                code = rd.main(["--root", str(root), "--summary", "--out", str(out),
                                "--replay", str(FIXTURES / "2026-10-03.json")])
            self.assertEqual(code, 0)
            self.assertEqual(json.loads(out.read_text()), json.loads(json.dumps(self.r)))


class Project(unittest.TestCase):
    def test_reads_requires_pins_and_toolchain(self):
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "lakefile.toml").write_text(
                'name = "X"\n[[require]]\nname = "Physlib"\ngit = "https://github.com/leanprover-community/physlib"\n'
                'rev = "master"\n[[require]]\nname = "mathlib"\n'
                'git = "https://github.com/leanprover-community/mathlib4.git"\nrev = "master"\n')
            (root / "lake-manifest.json").write_text(json.dumps({"packages": [
                {"name": "mathlib", "rev": "a" * 40, "inherited": False},
                {"name": "Physlib", "rev": "b" * 40, "inherited": False},
                {"name": "batteries", "rev": "c" * 40, "inherited": True}]}))
            (root / "lean-toolchain").write_text(lean("v4.34.0") + "\n")
            requires, pins, tc = rd.read_project(root)
        self.assertEqual(requires, [("Physlib", "leanprover-community/physlib", "master"),
                                    ("mathlib", "leanprover-community/mathlib4", "master")])
        self.assertEqual(pins, {"mathlib": "a" * 40, "Physlib": "b" * 40})
        self.assertEqual(tc, lean("v4.34.0"))

    def test_a_package_without_the_inherited_key_is_not_a_direct_pin_here_either(self):
        # the guard's meaning of "direct" (bump_manifest.direct_packages): a PR the resolver proposes
        # from such a manifest would be refused, so the resolver does not count it
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            (root / "lakefile.toml").write_text(
                'name = "X"\n[[require]]\nname = "mathlib"\n'
                'git = "https://github.com/leanprover-community/mathlib4"\nrev = "master"\n')
            (root / "lake-manifest.json").write_text(json.dumps({"packages": [{"name": "mathlib", "rev": "a" * 40}]}))
            (root / "lean-toolchain").write_text(lean("v4.34.0") + "\n")
            with self.assertRaises(RuntimeError):
                rd.read_project(root)

    def test_main_replays_the_repository_itself(self):
        # The checked-in manifest must be one the resolver can read, or the job fails closed.
        requires, pins, _ = rd.read_project(Path(__file__).resolve().parents[1])
        self.assertEqual(sorted(n for n, _, _ in requires), sorted(pins))


if __name__ == "__main__":
    unittest.main()
