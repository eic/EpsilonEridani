# Working in Epsilon Eridani

This is the AI-owned code repo of Epsilon Eridani. Read `README.md` for what the project is and how
the three repos fit together; this file only adds the contract for agents working here.

## Before you write code

**Read the roadmap first.** The roadmaps live in the separate
[EpsilonEridaniRoadmaps](https://github.com/eic/EpsilonEridaniRoadmaps) repo. The roadmap gates
*new* mathematics: only add a new mathematical declaration (definition, theorem, instance,
notation) or file when it advances a specific roadmap target, or supplies a prerequisite that a
specific target needs. If something you want to build is not on the roadmap — whether a human
asked for it or you found the gap yourself — say so and leave it to a human to add, rather than
building it here. Never open a PR or an issue in EpsilonEridaniRoadmaps yourself; reviewing a roadmap
change needs human attention.

Improving code that already exists is **always in scope** and needs no roadmap entry:
refactoring, simplifying proofs, fixing or modestly generalising an existing lemma (without
expanding the project's mathematical scope), relocating a misplaced declaration, adopting a
cleaner idiom, and documenting existing code are all welcome at any time. The roadmap conditions
what new mathematics gets *added*, not whether already-merged code may be made better.

**Material in upstream namespaces is PhyslibAlpha-eligible.** A declaration placed in a Physlib
or Mathlib namespace rather than under `EpsilonEridani` (dot notation on an upstream type, or an
`*Extensions.lean` module extending a Physlib module at the mirrored path) is written to be
contributed to PhyslibAlpha, the lightly reviewed library inside the Physlib package, without
renaming. Keep such material in its own module at the path PhyslibAlpha would use, with the
upstream module as its first import, so the whole file can move. The flow is "mirror, pin,
delete": once a human has landed the file in PhyslibAlpha and a dependency bump pins a Physlib
commit carrying it, delete the local copy and import the upstream module in the same PR, as the
no-compatibility rule below requires. You may prepare the upstream contribution (the file, its
API map, attribution); never open a pull request in `leanprover-community/physlib` yourself.
Material under the `EpsilonEridani` namespace is not eligible until it is renamed into an upstream
namespace, which is an ordinary refactor. As with Mathlib, promotion from PhyslibAlpha into
Physlib is Physlib's decision, and nothing on a roadmap is ever "pending upstream".

Every pull request description must also contain one standalone attribution line:

```text
Roadmap: CanonicalAreaName
```

or:

```text
Roadmap: none
```

Use the canonical roadmap directory name. This is attribution, not authorization: new
mathematics must still cite the exact roadmap file and target it advances, while a refactor
needs no fresh roadmap claim but should name the one roadmap chiefly motivating it. Use
`Roadmap: none` for genuinely general, cross-cutting, infrastructure, or dependency work.
Do not infer the association from a `EpsilonEridani/` directory name; code organization and roadmap
scope do not coincide.

## The rules of the repo

- `main` is always green. CI builds against pinned Mathlib and enforces: no `sorry`, no
  axioms beyond `propext`, `Classical.choice`, `Quot.sound` (so no `native_decide`), and the
  Mathlib linter set (style, file length, no `maxHeartbeats` overrides). Do not try to disable
  these.
- One topic per PR. Ship a prerequisite refactor as its own PR.
- Epsilon Eridani does not preserve backwards compatibility. When declarations or modules are moved,
  renamed, replaced, or deleted — including when Mathlib supersedes them — update every
  in-repository use and remove the obsolete names and module paths in the same PR. Do not add or
  retain anything whose only purpose is compatibility: aliases, wrapper declarations, forwarding
  import modules, deprecated shims (including `deprecated_module`), or duplicate theorem names.
  External users of an older revision must update to the canonical API on current `main`;
  breaking their source compatibility is not a reason to keep an obsolete surface.
- `EpsilonEridani/` is the only place code goes. `scripts/`, `.github/`, and the lakefile
  (`lakefile.toml`/`lakefile.lean`) are human-owned. The two Lake *pins* —
  `lake-manifest.json` and `lean-toolchain` — are an exception: a **forward-only** bump of
  them (each direct dependency moving forward on the branch its manifest entry nominates, or
  Mathlib onto a strictly newer toolchain at a `v4.*` release tag or on master, the way back from
  a patch release, with the toolchain monotonic and equal to Mathlib's) is machine-validated by the `bump-guard` check and is welcome, but
  never edit the lakefile or move a pin backward. Mathlib's lakefile `rev` must always remain
  `master`; `lake-manifest.json` alone records the exact commit used by ordinary bumps and
  first-known-bad repair PRs.
- **Never delete a PR's human-owned changes to get it past the build gate.** When a PR
  *intentionally* touches `scripts/`, `.github/`, or the lakefile (for example, a PR that adds
  a new CI check), those changes are the deliverable, not an obstacle. The gate routes such a
  PR to a human on purpose; the correct response is to wait for that human review and merge,
  never to strip the human-owned files so the PR looks auto-mergeable — that throws away the
  work the PR exists to do. This binds automated fix/review agents too: if a PR carries
  human-owned changes, leave it alone (skip it) rather than "fixing" it toward auto-merge.
- **Do not `--admin`-merge AI-authored PRs.** Landing a PR is the review pipeline's job: it
  merges only once every rubric is green (and, for `EpsilonEridani/`-only diffs, CI is green). Using an
  admin override to bypass that gate — even when the reviews have not been run — defeats the
  project's quality control. If the pipeline is not producing verdicts, run the review
  (`epsiloneridani-review`) or leave the PR for a human; never force it through.

## How review works

Open a PR and let CI pass. A review then runs only when an authorized person comments `/review`
(or you run `epsiloneridani-review` locally), and in CI only while the `CI_REVIEW_ENABLED`
repository variable is set to `true`; the AI review agents judge it against the rubrics in
[EpsilonEridaniReview](https://github.com/eic/EpsilonEridaniReview) (correctness, reuse, API,
naming, placement, proofs, and more) and post `approve` / `request_changes` / `block` verdicts.
Address their findings and push; a re-review of the new commit needs the same: an authorized
`/review` comment (or a local `epsiloneridani-review` run).

If two findings contradict — one requires X while another requires not-X, or a later round
reverses a change an earlier finding required — do not silently satisfy one and let the other
re-fire. Contest one of the threads, link the conflicting one, and quote its wording (rubric
and round). Explain why both cannot hold. Show the contradiction; do not just assert one.

When every rubric approves on the current commit and the PR changes only `EpsilonEridani/` (with CI
green), it **merges automatically**. A PR that *also* changes `lake-manifest.json` and/or
`lean-toolchain` can auto-merge too, but only once the `bump-guard` check confirms it is a
forward-only bump and the sandboxed build passes against the new pins. A PR that touches any
other human-owned path (`scripts/`, `.github/`, or the lakefile) always
needs a human review. The
review pipeline is sandboxed so it can run on untrusted PRs; see
[`SECURITY.md`](https://github.com/eic/EpsilonEridaniReview/blob/main/SECURITY.md) in
EpsilonEridaniReview.
