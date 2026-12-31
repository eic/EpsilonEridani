#!/usr/bin/env bash
# Set up LeanExplore over a published search index for a checkout, and print an MCP config
# for it: the Physlib index by default, the project's with --project, Mathlib's with --mathlib.
#
#   physlib-search-setup.sh [--project|--mathlib] <project-dir>
#
# Four steps, each skipped when its result is already there:
#   1. install LeanExplore at the commit .github/workflows/physlib-search-index.yml pins
#      (LEAN_EXPLORE_REPOSITORY, LEAN_EXPLORE_REV), the one that built the index, into a
#      Python environment of its own under $LEAN_EXPLORE_HOME;
#   2. fetch the index of the Physlib commit <project-dir>/lake-manifest.json pins (with
#      --mathlib, of the Mathlib commit it pins; with --project, the newest index of main
#      instead), check it against its published sha256 and unpack it under
#      $PHYSLIB_SEARCH_INDEX_DIR;
#   3. download the embedding model, at the revision that LeanExplore commit pins, to
#      $LEAN_EXPLORE_HOME/huggingface (queries are embedded locally, on the CPU);
#   4. print, on stdout, an MCP config ({"mcpServers": {"lean-explore": ...}}) that starts
#      LeanExplore's own MCP server over the index, all as absolute paths.
#
# The server so configured makes no network requests (HF_HUB_OFFLINE) and ranks without the
# cross-encoder (LEAN_EXPLORE_RANKING=fusion), which would need a second model and is slow
# on a CPU. Without an option the index covers Physlib only.
#
# With --project, step 2 fetches the project index instead: Physlib,
# the project's own declarations, and the part of TauCeti that the project builds on (the
# workflow's TAUCETI_MODULES says which), at the newest indexed commit of main. It is not the index
# of this checkout: it is whatever main held when it was built, with the Physlib and TauCeti
# commits main pinned then, and it is replaced as main moves. So a declaration it finds may be missing
# from, or different in, the checkout, and one that a branch adds is not in it. Each run asks
# the bucket for the newest, keeps it and the one before, and removes older ones.
#
# With --mathlib, step 2 fetches the index of the Mathlib commit the manifest pins, and the
# config names its server "lean-explore-mathlib", so that it can be put beside the config of
# one of the other two: a server reads one index. The index is an estimated five times
# the Physlib one and two to three times the project's (see docs/cache-infrastructure.md);
# how much memory a server over it uses has not been measured. The index of this Mathlib
# commit and the one used before it are kept.
#
# Run this again after a Physlib bump (with --mathlib, a Mathlib bump) or a change of
# LEAN_EXPLORE_REV, and with --project whenever a newer index of main is wanted. The fetch is redone for a new commit and the
# install for a new LEAN_EXPLORE_REV; the printed config names the new paths.
#
# Exit status: 0 with the config on stdout; 3 when no index is published (for the pinned
# Physlib or Mathlib commit, or with --project at all); 1 on any other failure. Progress goes to stderr.
#
#   LEAN_EXPLORE_HOME          installs and the model
#                              (default ${XDG_CACHE_HOME:-~/.cache}/epsiloneridani/lean-explore)
#   PHYSLIB_SEARCH_INDEX_DIR   indices
#                              (default ${XDG_CACHE_HOME:-~/.cache}/epsiloneridani/physlib-search-index)
#   PUBLIC_ARTIFACT_ENDPOINT   the bucket's public artifact prefix (default: the project's)
set -euo pipefail

SCOPE=physlib
case "${1:-}" in
  --project | --mathlib) SCOPE="${1#--}"; shift ;;
esac
PROJECT_DIR="$(cd "${1:?usage: physlib-search-setup.sh [--project|--mathlib] <project-dir>}" && pwd)"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WORKFLOW="$HERE/../.github/workflows/physlib-search-index.yml"
CACHE="${XDG_CACHE_HOME:-$HOME/.cache}/epsiloneridani"
LEAN_EXPLORE_HOME="${LEAN_EXPLORE_HOME:-$CACHE/lean-explore}"
INDEX_DIR="${PHYSLIB_SEARCH_INDEX_DIR:-$CACHE/physlib-search-index}"
# shellcheck source=scripts/lake-cache-common.sh
. "$HERE/lake-cache-common.sh"
lake_cache_public_endpoints

say() { echo "physlib-search-setup: $*" >&2; }
die() { say "$*"; exit 1; }

# The workflow is the one place these are written: an index is built by that LeanExplore
# commit and published under that prefix, so the reader must use the same two.
pin() { sed -n "s/^  $1: *\([^ #]*\).*$/\1/p" "$WORKFLOW" | head -n 1; }
REPOSITORY="$(pin LEAN_EXPLORE_REPOSITORY)"
REV="$(pin LEAN_EXPLORE_REV)"
PREFIX="$(pin BUCKET_PREFIX)"
[ "$SCOPE" != project ] || PREFIX="$(pin PROJECT_BUCKET_PREFIX)"
[ "$SCOPE" != mathlib ] || PREFIX="$(pin MATHLIB_BUCKET_PREFIX)"
[[ "$REPOSITORY" =~ ^https://[A-Za-z0-9._/-]+$ ]] || die "no LEAN_EXPLORE_REPOSITORY in $WORKFLOW"
[[ "$REV" =~ ^[0-9a-f]{40}$ ]] || die "no full LEAN_EXPLORE_REV in $WORKFLOW"
[[ "$PREFIX" =~ ^[A-Za-z0-9_-]+(/[A-Za-z0-9_-]+)*$ ]] || die "no bucket prefix in $WORKFLOW"
if [ "$SCOPE" = mathlib ]; then
  REF="$(python3 "$HERE/physlib_search_index.py" ref "$PROJECT_DIR/lake-manifest.json" mathlib)"
else
  REF="$(python3 "$HERE/physlib_search_index.py" ref "$PROJECT_DIR/lake-manifest.json")"
fi

# 1. One install per LeanExplore commit. The marker is written last, so a stopped install
#    is redone.
VENV="$LEAN_EXPLORE_HOME/${REV:0:12}"
PYTHON="$VENV/bin/python"
if [ ! -e "$VENV/.installed" ]; then
  say "installing LeanExplore ${REV:0:12} in $VENV"
  rm -rf "$VENV"
  mkdir -p "$LEAN_EXPLORE_HOME"
  # The CPU build of torch first: the default one brings several gigabytes of GPU libraries.
  # Where its index cannot be reached, the install below takes the default build instead.
  python3 -m venv "$VENV" >&2 || die "could not create $VENV"
  "$PYTHON" -m pip install --quiet torch --index-url https://download.pytorch.org/whl/cpu >&2 \
    || say "no CPU-only torch from download.pytorch.org; taking the default build"
  "$PYTHON" -m pip install --quiet "lean-explore[local] @ git+$REPOSITORY@$REV" >&2 \
    || die "could not install LeanExplore at $REV"
  # pip records the commit it built; it must be the pinned one.
  "$PYTHON" - "$REV" >&2 <<'PY' || die "the installed LeanExplore is not commit $REV"
import importlib.metadata, json, sys
url = json.loads(importlib.metadata.distribution("lean-explore").read_text("direct_url.json"))
assert url["vcs_info"]["commit_id"] == sys.argv[1], url
PY
  touch "$VENV/.installed"
fi

# 2. One directory per index, moved into place only when complete.
mkdir -p "$INDEX_DIR"
TMP="$(mktemp -d "$INDEX_DIR/.fetch.XXXXXX")"
trap 'rm -rf "$TMP"' EXIT
BASE="${PUBLIC_ARTIFACT_ENDPOINT%/}/$PREFIX"
describe() {  # <object>: its description to $TMP/description.json; exit 3 when there is none
  local code
  # The description is published after its archive, so a 404 here is "not indexed (yet)".
  code="$(curl -sS -o "$TMP/description.json" -w '%{http_code}' --connect-timeout 15 --retry 3 \
    --max-time 60 "$BASE/$1.json")" || code="000"
  if [ "$code" = 404 ]; then
    say "no index is published at $BASE/$1.json"
    exit 3
  fi
  [ "$code" = 200 ] || die "could not read $BASE/$1.json (HTTP $code)"
}
download() {  # <object>: its archive to $TMP/index.tar.gz
  curl -sSf --connect-timeout 15 --retry 3 --speed-limit 1024 --speed-time 60 --max-time 3600 \
    -o "$TMP/index.tar.gz" "$BASE/$1.tar.gz" || die "could not download $BASE/$1.tar.gz"
}
# The index of the commit the manifest pins, under a directory of its own that is moved into
# place only when complete. <library> names the index in the message; a third argument is
# the flag that tells unpack whose index it is (none for Physlib, the default).
fetch_pinned() {  # <data-dir> <library> [unpack flag]
  local data="$1" library="$2"
  shift 2
  [ ! -f "$data/lean_explore.db" ] || return 0
  describe "$REF"
  say "fetching the index of $library ${REF:0:12}"
  download "$REF"
  python3 "$HERE/physlib_search_index.py" unpack "$@" "$TMP/description.json" "$REF" \
    "$TMP/index.tar.gz" "$TMP/index"
  rm -rf "$data"
  mv "$TMP/index" "$data"
}
# Keep this index and the one used before it, which a running server may still read.
prune() {  # <prefix>: remove all but the two newest $INDEX_DIR/<prefix>-<commit> indices
  local kept=0 old
  while IFS= read -r old; do
    kept=$((kept + 1))
    [ "$kept" -le 2 ] || rm -rf "$old"
  done < <(ls -dt "$INDEX_DIR/$1"-???????????????????????????????????????? 2> /dev/null)
}
if [ "$SCOPE" = physlib ]; then
  DATA="$INDEX_DIR/$REF"
  fetch_pinned "$DATA" Physlib
elif [ "$SCOPE" = mathlib ]; then
  DATA="$INDEX_DIR/mathlib-$REF"
  fetch_pinned "$DATA" Mathlib --mathlib
  touch "$DATA"
  prune mathlib
else
  # The newest index replaces the one before it under one name. Between the upload of an
  # archive and of its description the two do not match, so a mismatch is read once more.
  for attempt in 1 2; do
    describe main
    COMMIT="$(python3 "$HERE/physlib_search_index.py" commit "$TMP/description.json")"
    DATA="$INDEX_DIR/project-$COMMIT"
    [ ! -f "$DATA/lean_explore.db" ] || break
    say "fetching the index of the project at ${COMMIT:0:12}"
    download main
    rm -rf "$TMP/index"
    if python3 "$HERE/physlib_search_index.py" unpack --project "$TMP/description.json" \
        "$COMMIT" "$TMP/index.tar.gz" "$TMP/index"; then
      rm -rf "$DATA"
      mv "$TMP/index" "$DATA"
      break
    fi
    [ "$attempt" = 1 ] || die "the index at $BASE/main.tar.gz is not the one its description names"
    say "the index may have been replaced while it was read; reading it again"
    sleep 5
  done
  python3 "$HERE/physlib_search_index.py" same "$TMP/description.json" \
    "{\"physlib_ref\": \"$REF\"}" \
    || say "note: this index holds another Physlib commit than the $REF this checkout pins"
  touch "$DATA"
  prune project
fi
[ ! -f "$DATA/name_clashes.json" ] \
  || say "names that two packages declare, and the module the index lists for each: $DATA/name_clashes.json"

# 3. At a fixed absolute path, passed to the server as HF_HOME, so that it does not depend on
#    the HOME the agent runs with.
HF_HOME_DIR="$LEAN_EXPLORE_HOME/huggingface"
HF_HOME="$HF_HOME_DIR" HF_HUB_DISABLE_XET=1 "$PYTHON" - >&2 <<'PY' || die "could not download the embedding model"
import inspect
from huggingface_hub import snapshot_download
from lean_explore.search import SearchEngine
from lean_explore.util.embedding_client import model_revision

model = inspect.signature(SearchEngine.__init__).parameters["embedding_model_name"].default
revision = model_revision(model)
assert revision, f"{model} has no pinned revision"
print(f"physlib-search-setup: embedding model {model} at {revision}")
snapshot_download(model, revision=revision)
PY

SERVER=lean-explore
[ "$SCOPE" != mathlib ] || SERVER=lean-explore-mathlib
python3 - "$PYTHON" "$DATA" "$HF_HOME_DIR" "$SERVER" <<'PY'
import json, sys
python, data, hf_home, server = sys.argv[1:]
print(json.dumps({"mcpServers": {server: {
    "command": python,
    "args": ["-m", "lean_explore.mcp.server", "--backend", "local", "--data-dir", data],
    "env": {"HF_HOME": hf_home, "HF_HUB_OFFLINE": "1", "LEAN_EXPLORE_RANKING": "fusion"},
}}}, indent=2))
PY
