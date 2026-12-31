# Lake artifact cache infrastructure

Where the build cache lives, who owns it, and which knob feeds which workflow.

## Mathlib download cache (GitHub Actions)

The main `ci.yml` workflow maintains a narrow snapshot of Mathlib's compressed download store:
`$MATHLIB_CACHE_DIR/*.ltar`. The `.ltar` files are content-addressed; cache-tool scratch files,
executables, and the unpacked `.lake` tree are not included. The local
`.github/actions/restore-mathlib-ltars` action sets `MATHLIB_CACHE_DIR` job-wide through
`$GITHUB_ENV`, defaulting to `$GITHUB_WORKSPACE/.mathlib-ltar-cache`; its `cache-dir` input can
override that location. Main publishes only after a non-exact restore: an exact key is immutable
and already contains this pin's snapshot. Before publishing, main runs `lake exe cache clean` so
the snapshot contains only files needed by the current pin; if pruning fails, it skips publication
instead of saving an unpruned snapshot. PR and merge-group jobs in `pr-build.yml` may restore this
trusted snapshot but never publish one. `pages.yml` and
`pr-profile.yml` are intentionally outside this initial rollout: `ci.yml` is included as the sole
publisher and `pr-build.yml` as the highest-volume consumer. `pr-profile.yml` has comparable
per-PR fetch volume but remains outside as a rollout control. Both excluded workflows continue
fetching into Mathlib's default cache directory.

Keys have the shape
`mathlib-ltar-v1-<os>-<arch>-<lean-toolchain hash>-<lake-manifest hash>`. An exact match reuses the
current pin. The restore prefix omits the manifest hash, so a Mathlib-only pin bump can start from
the newest snapshot for the same Lean toolchain and fetch only missing files. A toolchain bump has
no prefix match. In every case, `lake exe cache get` remains authoritative and downloads whatever
the snapshot lacks. This design mirrors Mathlib's own cache-snapshot warming in
`.github/workflows/build_template.yml` and `.github/actions/get-cache`, using `actions/cache`
instead of per-run artifacts.

GitHub Actions cache entries are immutable. If an entry is poisoned or the format becomes
incompatible, bump `mathlib-ltar-v1` once in
`.github/actions/restore-mathlib-ltars/action.yml`. To discard a single entry instead, find it with
`gh cache list --repo eic/EpsilonEridani` and delete its exact key with
`gh cache delete <key> --repo eic/EpsilonEridani`. A failed fetch also retries once with
`lake exe cache get!`, which forces every linked file to be downloaded and unpacked again.

Downloads go to the cache tool's default read endpoint. The escape hatch is a repository
variable. Every workflow that runs `lake exe cache get` (`ci.yml`, `pr-build.yml`,
`pr-profile.yml`, `nightly-verify.yml`, `pages.yml`) exports
`MATHLIB_CACHE_DEBUG_USE_LEGACY` from `vars.MATHLIB_CACHE_DEBUG_USE_LEGACY`. An operator
sets the variable to `1` to send reads back to the legacy storage endpoint, and clears it
to return to the default endpoint. Both changes apply on the next run, with no code
change: the tool treats unset, empty, `0`, and `false` alike as off. Local and radar runs
need no wiring; the cache tool reads the variable from the caller's environment.

The flag is temporary. It exists only for an easy rollback during the transition to the
default endpoint that leanprover-community/mathlib4@03616a12 introduced, and upstream
plans to retire it together with direct reads from the storage account. Remove this
wiring when the pinned cache tool drops the flag.

## Dependency build cache (GitHub Actions)

Mathlib's cache tool restores Mathlib and the packages Mathlib itself depends on, nothing else.
Every other dependency in `lake-manifest.json` (Physlib, TauCeti, and any added later) used to be
compiled from source on every build; Physlib alone was about 1,500 CPU-seconds of each PR build.

`ci.yml` on main therefore saves those packages' `.lake/build` trees after its build, and
`pr-build.yml` (PRs and the merge queue) restores them before the sandboxed build:

- `scripts/dependency_builds.py` decides the packages (the manifest minus `mathlib` and minus
  Mathlib's own manifest, so new dependencies are covered automatically), packs them into one
  archive, and validates the archive before unpacking: every member must be a regular file or
  directory under `<package>/.lake/build/`, or nothing is extracted. Members of a package no
  longer in the manifest are skipped.
- `.github/actions/restore-dependency-builds` restores the archive and unpacks it with the
  script next to it (`gate/scripts/` in `pr-build.yml`).
- The archive sits at `$RUNNER_TEMP/dependency-builds.tar`, a path identical in both workflows,
  because `actions/cache` hashes the `path` input into the entry's version and the two workflows
  build in different directories (`.` and `pr/`).

Keys have the shape
`dependency-builds-v1-<os>-<arch>-<lean-toolchain hash>-<lake-manifest hash>`, with the same
toolchain-prefix fallback as the Mathlib snapshot. Only main writes: `pr-build.yml` never saves,
so a PR cannot plant outputs a later build reuses. Lake still compares every module's trace, so
after a pin bump the stale outputs a prefix restore brings in are rebuilt, not trusted. Every
step is best-effort (`continue-on-error`): a miss or a refused archive means compiling the
dependencies from source, as before. To abandon a poisoned or incompatible entry, bump
`dependency-builds-v1` in the action and in nothing else.

## Bucket

The Lake artifact cache lives in a bucket on the National Research Platform's Nautilus Ceph
object store, which speaks the S3 API. It holds only this cache; the account that owns it owns
nothing else.

| | |
|---|---|
| S3 endpoint | `https://s3-central.nrp-nautilus.io` |
| Bucket | `epsiloneridani-cache` |
| Owner | the EIC EpsilonEridani account on Nautilus (`~/.s3cfg` on the operators' machines) |

The bucket is created and administered with `s3cmd`. The on-disk copy of the bucket policy
lives with the operator; the effective policy is readable with `s3cmd info s3://epsiloneridani-cache`.

## Bucket policy

Reads are anonymous. Lake's download path issues plain unauthenticated `curl` GETs and has no
way to sign them, so the two Lake prefixes must be publicly readable; only uploads use a key.
The policy grants two things to everyone:

- `s3:GetObject` on `artifacts/*` and `revisions/*`;
- `s3:ListBucket` on the bucket, unconditionally.

The second grant is not about listing. S3 answers a GET of a missing key with 403 unless the
caller may list the bucket, and only then with 404. Lake backtracks to an ancestor's revision
map only on a 404; any other status is a failed lookup, after which `scripts/lake-cache-get.sh`
discards the cache and the build starts from scratch. A `ListBucket` grant conditioned on
`s3:prefix` does not help: the 404-or-403 decision is made without a prefix in the request
context, so the condition never matches. The cost of the unconditional grant is that anyone can
list the bucket, which exposes nothing beyond the content-hashed artifacts the public GETs
already serve.

```json
{
  "Version": "2012-10-17",
  "Statement": [
    {
      "Sid": "LakeCacheAnonymousRead",
      "Effect": "Allow",
      "Principal": "*",
      "Action": ["s3:GetObject"],
      "Resource": [
        "arn:aws:s3:::epsiloneridani-cache/artifacts/*",
        "arn:aws:s3:::epsiloneridani-cache/revisions/*"
      ]
    },
    {
      "Sid": "LakeCacheMissIs404",
      "Effect": "Allow",
      "Principal": "*",
      "Action": ["s3:ListBucket"],
      "Resource": ["arn:aws:s3:::epsiloneridani-cache"]
    }
  ]
}
```

Apply it with `s3cmd setpolicy <file> s3://epsiloneridani-cache`. To check it, an anonymous GET
of an unpublished revision map must answer 404, not 403:

```bash
curl -s -o /dev/null -w "%{http_code}\n" \
  https://s3-central.nrp-nautilus.io/epsiloneridani-cache/revisions/eic/EpsilonEridani/tc/leanprover--lean4---v4.34.1/0000000000000000000000000000000000000000.jsonl
```

## Endpoints

There is no separate public domain: reads and uploads use the same S3 host, reads anonymously
and uploads with the key. The variables hold only the prefix; Lake appends the scope.

| Purpose | Value | Used by |
|---|---|---|
| `LAKE_CACHE_ARTIFACT_ENDPOINT_PUBLIC` | `https://s3-central.nrp-nautilus.io/epsiloneridani-cache/artifacts` | `pr-build.yml`, `ci.yml`, `lint-full.yml`, `nightly-verify.yml`, `pages.yml`, `pr-profile.yml` reads, and `physlib-search-index.yml` |
| `LAKE_CACHE_REVISION_ENDPOINT_PUBLIC` | `https://s3-central.nrp-nautilus.io/epsiloneridani-cache/revisions` | the same reads, and `loogle-index.yml` |
| `LAKE_CACHE_ARTIFACT_ENDPOINT` | `https://s3-central.nrp-nautilus.io/epsiloneridani-cache/artifacts` | `publish-lake-cache` upload; the `publish` jobs of `loogle-index.yml` and `physlib-search-index.yml` |
| `LAKE_CACHE_REVISION_ENDPOINT` | `https://s3-central.nrp-nautilus.io/epsiloneridani-cache/revisions` | `publish-lake-cache` upload; `loogle-index.yml` `publish` job |
| `LAKE_CACHE_KEY` (secret) | `<ACCESS_KEY_ID>:<SECRET>`, read-write | `publish-lake-cache` job and the `publish` jobs of `loogle-index.yml` and `physlib-search-index.yml` only |

Lake service names: `epsiloneridani-public` for reads, `epsiloneridani-s3` for uploads. Object
keys are `artifacts/eic/EpsilonEridani/<hash>.art` and
`revisions/eic/EpsilonEridani/tc/<toolchain>/<revision>.jsonl`, where the toolchain is the elan
name with `/` written as `--` and `:` as `---`.

Uploads are signed as Lake signs them, with curl's `--aws-sigv4 aws:amz:auto:s3`, so the SigV4
region is the literal `auto`. Ceph accepts that; a plain AWS S3 bucket would not, so moving this
cache to AWS would also mean giving the upload step's curl a real region.

## Publisher credential

The GitHub Actions secret `LAKE_CACHE_KEY` contains the S3 access-key pair of a dedicated
Nautilus application key with object read/write access to `epsiloneridani-cache`. It is not an
operator's personal key.

When rotating it, create the replacement key, install the new
`<ACCESS_KEY_ID>:<SECRET_ACCESS_KEY>` pair as `LAKE_CACHE_KEY`, and let an isolated
`publish-lake-cache` job publish an exact revision before revoking the old key. Do not put the
key value in a repository variable or expose it to the build job.

## Contributors

The read endpoints above are anonymous and are not secrets, so `scripts/lake-cache-get.sh` defaults
to them and a contributor needs no configuration:

```bash
bash scripts/lake-cache-get.sh .
```

This is the second half of a working local build and the README documents it as such. Skipping it
does not fail anything; it compiles the whole library from source instead, which is why its absence
went unnoticed for as long as it did. CI keeps passing the endpoints explicitly from the
`LAKE_CACHE_*_PUBLIC` repo variables and reaches the script only when those are set, so the defaults
never decide what CI does.

## Why the upload is its own job

`ci.yml` publishes in two jobs. `build` compiles main and *stages* the artifacts; the separate
`publish-lake-cache` job holds `LAKE_CACHE_KEY` and uploads them. The split is a trust boundary,
not a convenience.

`build` runs `lake build` unsandboxed, as the runner user, on whatever landed on main, and Lean
executes code at elaboration time. `run_cmd`, `initialize` and macro-time IO are all unrestricted:
the scope, import-boundary and `set_option` guards are textual scans, and a file that writes
during elaboration exits 0 with no diagnostic. Such code runs with the runner user's privileges,
so it can rewrite `$HOME/.elan/bin/lake`, prepend a directory to every later step's `PATH` through
`$GITHUB_PATH`, or set `LD_PRELOAD` or `BASH_ENV` for every later step through `$GITHUB_ENV`.
Hardening the individual commands that touch the key does not help: any secret placed in a later
step of that job is a secret placed in reach of code that landed on main. (This is not reachable
from an unmerged PR, which compiles only under bwrap in `pr-build.yml`, with writes confined to
`base/.lake` and no secret in the sandbox's `--env` allowlist.)

So `build` runs `lake cache stage`, which needs no credential and touches no network, and hands
the staging directory to `publish-lake-cache` as a workflow artifact: about 60 MB, one flat
directory of `.ltar` files plus the mappings. That job checks out exactly one file and has no Lake
workspace and no dependencies, so no code from this repository or from Mathlib runs anywhere in
it, and it takes no `GITHUB_TOKEN` scopes. It does not run Lake either: it `PUT`s each staged file
with curl, one object at a time, under the object keys above, and the revision map last.

`lake cache put-staged` would do the same job, but it sends every artifact in one parallel curl
batch, fails the whole batch on any single bad response, and resends all of them on the next
call. The endpoint answers about 1% of `PUT`s with a bare `302` or an HTTP/2 stream error, so a
batch of ~165 artifacts rarely got through and retrying it did not converge. The workflow instead
retries each object until it answers `200`, over HTTP/1.1.

Nothing the build job reports is trusted there. `publish-lake-cache` reads `lean-toolchain` from
the repository at the revision it publishes, because the toolchain names the revision map's key.
Taking that name from the build job would hand the choice straight back to code that landed on
`main`, which can rewrite `lean-toolchain` on disk or poison the reporting step through
`$GITHUB_ENV`. Its shape is re-checked against `leanprover/lean4:` releases, and it must equal
what the build job reports it built with.

With no workspace, the publisher cannot derive the toolchain and platform halves of the upload
scope, so it writes the map under the toolchain and no platform. That is the scope `lake cache put`
derived, verified by comparing the revision URLs the two emit, which are identical:
`revisions/eic/EpsilonEridani/tc/leanprover--lean4---<version>/<rev>.jsonl`. The platform is
absent because `lakefile.toml` sets `platformIndependent = true`; the staging step fails loudly if
that ever stops being true, since a silent mismatch would publish under a scope `pr-build` never
reads.

The staged tree arrives from a job that ran code that landed on main, so `publish-lake-cache`
checks it before uploading it: the tree must be a flat directory of regular files, and
every string in the mappings must be a plain `<hash>.<ext>` artifact name. The upload step
itself re-checks each staged file name against `<hash>[.<ext>]`. The mappings check matters
downstream: Lake parses an artifact name as everything after the first dot and joins it to a local
directory without checking that the result stays inside, so a published map with a name like
`0.art/../../../proc/self/environ` would steer every `lake cache get` that reads it outside its
cache.

## The Loogle index

[Loogle](https://github.com/nomeata/loogle) searches declarations by the shape of their
statement. Run locally against the pinned Mathlib it needs an index, which takes about two
minutes to build and is about 400 MB. `.github/workflows/loogle-index.yml` builds that index
and stores it in this bucket as a Lake cache artifact; `scripts/loogle-index-get.sh` fetches
it. Nothing else in CI reads it: it exists for agents that author or review with a local
Loogle. The workflow is dormant unless the repository variable `LOOGLE_INDEX` is `true`.

| | |
|---|---|
| Scope | `eic/EpsilonEridani/loogle/<Loogle commit, 12 digits>/x86_64-unknown-linux-gnu/Mathlib` |
| Artifact | `artifacts/<scope>/<content hash>.art`, named `<content hash>.loogle-index` by the map |
| Map | `revisions/<scope>/<key>.jsonl`: Lake's schema line, then `["<key>","<content hash>.loogle-index"]` |
| Key | the Lake `depHash` of `Mathlib.olean`, from `Mathlib.trace` |

- **Keyed by the pins, not by the commit.** The key is the value Loogle itself compares
  before it reads an index, and it changes only when the Mathlib or toolchain pin does. One
  index therefore serves every branch at the same pins, and the workflow publishes one per
  bump: it runs when `lake-manifest.json` or `lean-toolchain` changes on `main` and stops
  early when the map for the current key is already public.
- **Its own scope.** `lake cache get` downloads every artifact a map names, so the index is
  kept out of the project's revision maps: a build never downloads it.
- **Fetched through Lake.** `lake cache get --rev` accepts only a Git revision of the package,
  so the fetch script downloads the map by key, checks that it is exactly a one-entry index
  map for that key, and hands it to `lake cache get <map> --scope <scope>`, which downloads
  the artifact and verifies its content hash. It uses a cache directory of its own.
- **Mathlib only.** Loogle indexes one root module, and the dependency roots `Physlib` and
  `TauCeti` are not built here (Lake builds only the modules the project imports).
  Declarations of those libraries and of the project itself are not in the index.
- **The same split as the olean upload.** The `index` job runs Lean code (Mathlib's `cache`
  executable, the Loogle build, Loogle importing Mathlib; never an EpsilonEridani module) and
  holds no secret. The `publish` job holds `LAKE_CACHE_KEY`, checks the staged files with
  `scripts/loogle_index.py` before the key-bearing step, and in that step runs only `curl`.
- **Trust.** Loogle loads an index without validating its contents, and Lake's content hash
  is not cryptographic. An index is as trustworthy as the bucket's writer, like the oleans.
- **Assumptions to recheck on a toolchain bump.** Lake accepting an artifact extension and a
  map key it does not know is observed behaviour, not a documented contract. The workflow
  round-trips every index through the fetch script and the pinned Lake before publishing, so
  a change shows up there as a failed run, with nothing published.

### What the index covers, and why not more

The index is rooted at `Mathlib`: it answers for Mathlib and what Mathlib imports, and for
nothing else. A client should not read "no hits" as "does not exist" for anything that
would live in Physlib, TauCeti or this project.

| Library | In the Loogle index | Where to search instead |
|---|---|---|
| Mathlib, Batteries, core | yes | by meaning: the Mathlib search index below (Mathlib only) |
| Physlib | no | the Physlib search index below |
| TauCeti | no | the project's search index below (the part the project builds on), `grep` |
| This project | no | the project's search index below, `grep` |

- **Why.** Loogle maps every `.olean` file of the indexed modules into memory, three files
  per module. An index that also covered the project and the Physlib and TauCeti modules it
  imports was built as a trial (a generated module importing all of the project; 5 minutes,
  520 MB) and answered correctly, but it maps about 40,000 files, which is more than the
  kernel's default `vm.max_map_count` of 65,530 allows: Loogle then fails to start with
  "Cannot allocate memory". It worked with the limit raised to 1,048,576, which needs root.
- **The limit cannot be raised on the main authoring and review host,** so that index is
  not built, and `scripts/loogle-setup.sh` offers only the Mathlib one. A host where
  `sysctl vm.max_map_count` already reports a few hundred thousand or more could serve the
  wider index; nothing here builds it yet.
- **A second limit:** Lake builds only the modules of Physlib and TauCeti that the project
  imports, so their unimported modules have no `.olean` files and could not be indexed by
  Loogle in any case.

### Using the index

`scripts/loogle-setup.sh` does the client side in one step, for a checkout that already has
Mathlib's oleans (`lake exe cache get`):

```bash
bash scripts/loogle-setup.sh . > loogle-mcp.json   # exit 3: no index published for these pins
```

- It builds Loogle at the workflow's `LOOGLE_REV` with the project's toolchain (once per
  commit and toolchain, under `~/.cache/epsiloneridani/loogle`, with
  `scripts/loogle-build.sh`, which the workflow also builds with), fetches the index with
  `scripts/loogle-index-get.sh`, and prints an [MCP](https://modelcontextprotocol.io) config.
- The config starts `scripts/loogle_mcp.py`, a server with one tool, `loogle`, that keeps
  one Loogle process running over the index. It needs only Python 3 and makes no network
  requests.
- All paths in the config are absolute, including this checkout's. Run the script again
  after a Mathlib or toolchain bump, or a change of the workflow's `LOOGLE_REV`. The index is
  then refetched; Loogle is rebuilt only when the toolchain or `LOOGLE_REV` changed (a
  Mathlib-only bump reuses the build). The config names the new files. A server started on a
  stale index reports that on the first query instead of answering.
- The first query waits for Loogle to load the oleans: seconds when they are in the page
  cache, minutes when they are read cold from disk (233 s was measured once). Loogle maps
  about 6 GB of oleans while it runs.

Without MCP, the same pieces by hand:

```bash
INDEX="$(bash scripts/loogle-index-get.sh . <LOOGLE_REV>)"
lake env /path/to/loogle --json --interactive --module Mathlib --index-mode read --index-file "$INDEX"
```

`read` refuses an index whose recorded `depHash` is not that of these oleans, so a stale index
is an error at start. Damage in transit is caught earlier, by Lake's content-hash check at
download. Nothing checks the contents themselves: a corrupted or altered file that passes both
checks is not detected.

## Cost

Nautilus object storage is allocated to the project rather than metered per request, so there
is no per-read bill to estimate. Each build fetches one map plus one artifact per module it
reuses, a few hundred small objects, and each publication writes about the same. Keep an eye on
the bucket's size if the allocation is ever tightened; artifacts are immutable and nothing
prunes them, so the bucket grows with every published revision.

A Loogle index adds about 400 MB per Mathlib or toolchain bump, stored uncompressed, which is
several times what a revision's oleans add. Nothing prunes old indices either.

A Physlib search index adds about 100 MB per Physlib bump, and is not pruned either. The
search index of the project is one object that each build replaces, so it does not add up.
A Mathlib search index adds an estimated 0.7 GB per Mathlib bump, and is not pruned.

## The Physlib search index

[LeanExplore](https://github.com/lean-explore/lean-explore) searches declarations by meaning,
from an embedding of each declaration's description. `.github/workflows/physlib-search-index.yml`
builds such an index of the pinned Physlib and stores it in this bucket. Nothing in CI reads
it: it is there for evaluating semantic search for authoring and review agents. The workflow
is dormant unless the repository variable `PHYSLIB_SEARCH_INDEX` is `true`.

| | |
|---|---|
| Builder | [`eic/lean-explore`](https://github.com/eic/lean-explore) at the commit the workflow pins |
| Index | `artifacts/eic/lean-explore/physlib-index/<Physlib commit>.tar.gz`, about 100 MB |
| Description | `artifacts/eic/lean-explore/physlib-index/<Physlib commit>.json`: `physlib_ref`, `sha256` and `size` of that index |
| Pointer | `artifacts/eic/lean-explore/physlib-index/latest.json`: a copy of the newest index's description |
| Index with the project | `artifacts/eic/lean-explore/project-index/main.tar.gz` and `main.json`: see "The project's own declarations" below |

- **Keyed by the Physlib commit.** The workflow runs when `lake-manifest.json` or the
  workflow file changes on `main`, or when started by hand, and stops early when the index of
  the pinned Physlib commit is already public.
- **Not immutable.** A run started by hand with `force` builds again and replaces the
  published archive, its description and `latest.json`. A consumer that kept an earlier
  `sha256` for that commit then sees a mismatch and must read the description again.
- **No language model.** Each declaration is described by its own docstring, and the
  embeddings are computed on the runner, with an embedding model the builder loads at a
  pinned revision from Hugging Face. A build embeds only the docstrings whose
  embedding it does not already have: minutes then, and from about a quarter of an hour to
  several hours for a first build, depending on the runner's processor. It takes earlier
  embeddings from an unfinished run, if this repository's Actions cache holds one (a failed
  or cancelled run saves its work there, and the newest is used even if it was of an earlier
  Physlib commit), and otherwise from the newest published index.
- **Plain objects, not Lake artifacts.** The files sit under the `artifacts/` prefix only
  because that prefix is publicly readable; no revision map names them, so Lake never
  downloads them.
- **The same split as the olean upload.** The `resolve` job asks
  `scripts/physlib_search_index.py` what to build and how it is named, as the setup script
  does. The `index` job runs
  third-party code (LeanExplore, its Python dependencies, the sources it indexes), checks out
  nothing of this repository, and holds no secret. The `publish` job holds `LAKE_CACHE_KEY`, checks out nothing, checks the
  one archive it was handed, and in the key-bearing step runs only `curl`.
- **Trust.** The archive is checked only for its form. An index is as trustworthy as the
  pinned builder, the bucket's writer, and this repository's Actions cache, since embeddings
  are carried over from both stores.
- **A temporary home.** The same workflow lives in `eic/lean-explore`, which has no bucket key
  of its own yet. The object names are the ones that workflow uses, so that it can take over
  unchanged; this workflow is then deleted.

### The project's own declarations

A second index holds the same Physlib declarations, the project's own at a commit of `main`,
and those of the part of the pinned TauCeti that the project builds on. `.github/workflows/project-search-index.yml` calls the workflow above with the scope
`project`; it is dormant unless the repository variable `PROJECT_SEARCH_INDEX` is `true`.

- **Built on pushes to `main`** that change `EpsilonEridani/`, `lake-manifest.json` or the
  workflows, or when started by hand on `main`; started on another branch it does nothing,
  as the index is published under the name of `main`. Runs do not overlap, and of those that wait only the
  newest is kept, so several pushes in a row give one index.
- **Only the newest is kept.** `main.tar.gz` and `main.json` (`commit`, `physlib_ref`,
  `tauceti_ref`, `sha256`, `size`) are replaced by each build. The archive is uploaded before its
  description, so for a moment the two do not match; a reader that sees a checksum mismatch
  reads both again.
- **Read from source.** LeanExplore's parser reads the `.lean` files of each commit from a
  clone; nothing is compiled, and the project's Lake cache is not used. The same holds for
  the Physlib index: the `--run-doc-gen4` option of the parse step only fetches the sources
  of packages that are read this way, and doc-gen4 itself is not run.
- **A part of TauCeti.** TauCeti has about 77,000 modules and 914,000 documented
  declarations, too many to embed. The index takes the modules that a file of the project
  imports itself (388, with 8,800 docstrings, at the time of writing) and those that at
  least `TAUCETI_MIN_IMPORTERS` of them import, through other TauCeti modules too when
  `TAUCETI_MODULES` is `transitive`, or themselves only when it is `direct`. Both are set
  in the workflow's `env`; `none` leaves TauCeti out. The selection is made from `import`
  lines on every build, so it follows the project's imports.

  | `TAUCETI_MODULES` | `TAUCETI_MIN_IMPORTERS` | Modules | Docstrings |
  |---|---|---|---|
  | `transitive` (the setting) | 1 | 2,844 | 52,100 |
  | `transitive` | 3 | 2,032 | 39,100 |
  | `transitive` | 10 | 1,156 | 24,200 |
  | `direct` | 1 | 1,017 | 21,300 |
  | `direct` | 3 | 412 | 9,800 |

  With `transitive` and 1 it is every TauCeti module that the project's build reads. A
  lemma in a module that nothing of the project imports yet is not found.
- **Embeddings are reused** from the index it replaces, or for the first build from the
  newest Physlib index, so a build embeds only docstrings that are new or changed. The first
  build embeds every documented declaration of the project and of the TauCeti part, about
  68,000 at the time of writing: two hours on a fast runner, and on a slow one more than
  one run. The embedding step stops itself three hours after the job starts, the run
  fails, and its embeddings are saved; the next run continues from them. A TauCeti bump
  embeds what changed in the selected modules.
- **Not the index of a checkout.** It is `main` as it was when the index was built. A
  declaration that a branch adds is not in it; one that was merged since the checkout was
  made is. For reviewing a pull request that is already merged it is therefore the wrong
  index: it holds the declarations that pull request added.
- **Not covered:** Mathlib, and the rest of TauCeti. Declarations without a docstring are
  found by name only.
- **A name that two packages declare is listed once,** for the first of TauCeti, Physlib
  and the project. At the time of writing 200 are: 178 in PhyslibAlpha's copies of TauCeti
  modules (`PhyslibAlpha.Mathematics.TauCeti`), 21 Physlib declarations with the name of a
  TauCeti one, and one of the project that PhyslibAlpha also has. TauCeti is first because
  the project imports TauCeti's modules and none of the copies. A copy can generally not
  be imported next to its original either: Lean refuses two declarations of one name
  unless they are the same theorem.
  Every build lists them in `name_clashes.json` of the index (the setup script says where
  it is), with the name, the module left out and the module listed instead. The summary of
  the workflow run shows the pairs of modules with the most such names, at most 60, and
  none whose module name is not a plain one; the file is the full list. An entry says only
  that two declarations have one name. The two modules can generally not be imported
  together, and the one left out may be a copy of the other: before deleting either,
  check that the statements are the same.

### The Mathlib search index

A third index holds Mathlib alone, at the commit `lake-manifest.json` pins. Loogle already
finds a Mathlib declaration by its name or the shape of its statement; this one finds it
from a description in words, for the declarations that have a docstring.

- **An index of its own,** not a part of the project's. It changes only with a Mathlib
  bump, while the project's index is replaced on every push to `main`, and it is an
  estimated five times the Physlib index and two to three times the project's. A
  LeanExplore server reads one index, so a client that wants both runs two servers.
- **Dormant** unless the repository variable `MATHLIB_SEARCH_INDEX` is `true`.
  `.github/workflows/mathlib-search-index.yml` calls the workflow above with the scope
  `mathlib` on pushes to `main` that change `lake-manifest.json` or the workflows, or when
  started by hand. Once the index of the pinned Mathlib commit is published, a push that
  does not move the pin builds nothing; until then, every triggering push and every manual
  start builds, continuing an unfinished one.
- **Objects,** under `eic/lean-explore/mathlib-index/`, named as for Physlib:
  `<Mathlib commit>.tar.gz`, `<Mathlib commit>.json` (`mathlib_ref`, `sha256`, `size`) and
  `latest.json`.
- **Size,** at the time of writing: 8,786 modules and 259,927 declarations, read from
  source in 9 minutes with the clone; 73,694 of them have a docstring and are embedded. The
  other 72% are found by name only, which Loogle does as well. The archive is an estimated
  0.7 GB and unpacks to an estimated 1.3 GB, extrapolated from the Physlib index; no
  Mathlib index had been built when this was written.
- **The first build takes more than one run on a slow runner.** At the rates measured for
  the Physlib index, embedding takes about 2.3 hours on a fast runner and about 15 on a
  slow one. The embedding step stops itself once the job has run three hours, the run fails,
  and its embeddings are saved in the Actions cache, under a key of its own per run.
  A save holds all of `data`: the run's own extraction and every one it restored, each
  about as large as the index, so a save grows by about one index per continued run —
  the four saves of a slow first build of about five runs hold one, two, three and four
  extractions, ten in all and an estimated 13 GB, past the repository's 10 GB of Actions
  cache, and the oldest saves, superseded, are evicted. The next run continues from the newest: as for the Physlib index, it takes
  earlier embeddings from an unfinished run, if this repository's Actions cache holds one
  (the newest, even if it was of an earlier Mathlib commit, and it may lack what the last
  successful run embedded), and otherwise from the newest published index, embedding only
  the docstrings whose embedding it does not already have; a bump that finds no unfinished
  run embeds only what is new or changed. There is no automatic retry: the next
  triggering push or manual start continues the build.
- **Not covered:** Batteries, Aesop and the other packages Mathlib depends on, and core.

### Using the search index

`scripts/physlib-search-setup.sh` does the client side in one step:

```bash
bash scripts/physlib-search-setup.sh . > physlib-search-mcp.json   # exit 3: no index for this pin
```

- It installs LeanExplore at the workflow's `LEAN_EXPLORE_REV` into a Python environment of
  its own (once per commit, under `${XDG_CACHE_HOME:-~/.cache}/epsiloneridani/lean-explore`,
  or `$LEAN_EXPLORE_HOME`), fetches the index
  of the Physlib commit `lake-manifest.json` pins, checks it against its published `sha256`,
  unpacks it, downloads the embedding model at the pinned revision, and prints an
  [MCP](https://modelcontextprotocol.io) config.
- The config starts LeanExplore's own MCP server over the index. Its main tool is `search`
  (by name or by meaning); the others read a hit's source, docstring and dependencies.
- The server makes no network requests: the model is read from the directory the setup
  downloaded it to, which the config names as an absolute `HF_HOME`, so it does not depend on
  the `HOME` the agent runs with (`HF_HUB_OFFLINE`), and queries are embedded on the CPU. It ranks without
  LeanExplore's cross-encoder (`LEAN_EXPLORE_RANKING=fusion`), which needs a second model
  and is slow on a CPU.
- All paths in the config are absolute. Run the script again after a Physlib bump or a
  change of `LEAN_EXPLORE_REV`: the fetch is redone for a new Physlib commit, the install
  for a new `LEAN_EXPLORE_REV`.
- Only the exact commit is served. Between a Physlib bump and the end of the workflow run
  that indexes it, the script exits 3 rather than serve the index of an earlier commit.
- With `--project` before the directory, the script fetches the index with the project's own
  declarations and the TauCeti part instead: the newest one, whatever commits of `main`, Physlib and TauCeti it holds
  (it says so when the Physlib commit is not the checkout's). Each run asks the bucket for
  the newest and removes all but the last two it fetched; a server started from an earlier
  config keeps working until its index is removed. In `search`, the `packages` argument
  (`physlib`, `tauceti`, `epsiloneridani`) restricts a query to some of them.
- With `--mathlib` before the directory, the script fetches the Mathlib index of the pinned
  Mathlib commit instead (exit 3 when there is none) and names the server
  `lean-explore-mathlib` in the config, so that the config can be merged with the one of
  another index. The install and the model are shared. It keeps the index of this Mathlib
  commit and the one used before it. Each server loads the embedding model and its index
  into memory; how much a server over the Mathlib index uses has not been measured.
- Size and time: the install is 6 GB with the default build of torch (the CPU build, which
  the script tries first, is smaller), the model 1.2 GB, an unpacked index about 250 MB
  (the Mathlib index is an estimated 1.3 GB; see "The Mathlib search index"). The first query
  loads the model (7 to 47 s measured); later ones took 0.2 to 0.8 s.
- The archive is checked for its hash and its form (plain files below one directory), not
  for its contents: see "Trust" above.

## Related

- `scripts/lake-cache-get.sh` keeps hash-verified artifacts while retrying only
  missing downloads. If all three attempts remain incomplete, it discards the
  partial cache rather than handing it to the offline sandbox.
- https://github.com/leanprover/lean4/issues/14670, open: Lake fails a build over a cache miss it
  has already recovered from.
- https://github.com/leanprover/lean4/pull/14651, merged: `lake cache get` exit status was
  unreliable. Ships in v4.34.0, not backported to v4.33.0.
