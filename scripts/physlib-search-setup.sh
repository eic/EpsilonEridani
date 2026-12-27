#!/usr/bin/env bash
# Set up LeanExplore over the published Physlib search index for a checkout, and print an MCP
# config for it.
#
#   physlib-search-setup.sh <project-dir>
#
# Four steps, each skipped when its result is already there:
#   1. install LeanExplore at the commit .github/workflows/physlib-search-index.yml pins
#      (LEAN_EXPLORE_REPOSITORY, LEAN_EXPLORE_REV), the one that built the index, into a
#      Python environment of its own under $LEAN_EXPLORE_HOME;
#   2. fetch the index of the Physlib commit <project-dir>/lake-manifest.json pins, check it
#      against its published sha256 and unpack it under $PHYSLIB_SEARCH_INDEX_DIR;
#   3. download the embedding model, at the revision that LeanExplore commit pins, to
#      $LEAN_EXPLORE_HOME/huggingface (queries are embedded locally, on the CPU);
#   4. print, on stdout, an MCP config ({"mcpServers": {"lean-explore": ...}}) that starts
#      LeanExplore's own MCP server over the index, all as absolute paths.
#
# The server so configured makes no network requests (HF_HUB_OFFLINE) and ranks without the
# cross-encoder (LEAN_EXPLORE_RANKING=fusion), which would need a second model and is slow
# on a CPU. The index covers Physlib only: not Mathlib, TauCeti or the project itself.
#
# Run this again after a Physlib bump or a change of LEAN_EXPLORE_REV. The fetch is redone
# for a new Physlib commit and the install for a new LEAN_EXPLORE_REV; the printed config
# names the new paths.
#
# Exit status: 0 with the config on stdout; 3 when no index is published for the pinned
# Physlib commit; 1 on any other failure. Progress goes to stderr.
#
#   LEAN_EXPLORE_HOME          installs and the model
#                              (default ${XDG_CACHE_HOME:-~/.cache}/epsiloneridani/lean-explore)
#   PHYSLIB_SEARCH_INDEX_DIR   indices
#                              (default ${XDG_CACHE_HOME:-~/.cache}/epsiloneridani/physlib-search-index)
#   PUBLIC_ARTIFACT_ENDPOINT   the bucket's public artifact prefix (default: the project's)
set -euo pipefail

PROJECT_DIR="$(cd "${1:?usage: physlib-search-setup.sh <project-dir>}" && pwd)"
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
[[ "$REPOSITORY" =~ ^https://[A-Za-z0-9._/-]+$ ]] || die "no LEAN_EXPLORE_REPOSITORY in $WORKFLOW"
[[ "$REV" =~ ^[0-9a-f]{40}$ ]] || die "no full LEAN_EXPLORE_REV in $WORKFLOW"
[[ "$PREFIX" =~ ^[A-Za-z0-9_-]+(/[A-Za-z0-9_-]+)*$ ]] || die "no BUCKET_PREFIX in $WORKFLOW"
REF="$(python3 "$HERE/physlib_search_index.py" ref "$PROJECT_DIR/lake-manifest.json")"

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

# 2. One directory per Physlib commit, moved into place only when complete.
DATA="$INDEX_DIR/$REF"
if [ ! -f "$DATA/lean_explore.db" ]; then
  mkdir -p "$INDEX_DIR"
  TMP="$(mktemp -d "$INDEX_DIR/.fetch.XXXXXX")"
  trap 'rm -rf "$TMP"' EXIT
  BASE="${PUBLIC_ARTIFACT_ENDPOINT%/}/$PREFIX"
  # The description is published after its archive, so a 404 here is "not indexed (yet)".
  code="$(curl -sS -o "$TMP/description.json" -w '%{http_code}' --connect-timeout 15 --retry 3 \
    --max-time 60 "$BASE/$REF.json")" || code="000"
  if [ "$code" = 404 ]; then
    say "no index is published for Physlib $REF"
    exit 3
  fi
  [ "$code" = 200 ] || die "could not read $BASE/$REF.json (HTTP $code)"
  say "fetching the index of Physlib ${REF:0:12}"
  curl -sSf --connect-timeout 15 --retry 3 --speed-limit 1024 --speed-time 60 --max-time 1800 \
    -o "$TMP/index.tar.gz" "$BASE/$REF.tar.gz" || die "could not download $BASE/$REF.tar.gz"
  python3 "$HERE/physlib_search_index.py" unpack "$TMP/description.json" "$REF" \
    "$TMP/index.tar.gz" "$TMP/index"
  rm -rf "$DATA"
  mv "$TMP/index" "$DATA"
fi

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

python3 - "$PYTHON" "$DATA" "$HF_HOME_DIR" <<'PY'
import json, sys
python, data, hf_home = sys.argv[1:]
print(json.dumps({"mcpServers": {"lean-explore": {
    "command": python,
    "args": ["-m", "lean_explore.mcp.server", "--backend", "local", "--data-dir", data],
    "env": {"HF_HOME": hf_home, "HF_HUB_OFFLINE": "1", "LEAN_EXPLORE_RANKING": "fusion"},
}}}, indent=2))
PY
