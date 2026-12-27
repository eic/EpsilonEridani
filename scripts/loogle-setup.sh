#!/usr/bin/env bash
# Set up Loogle over the published index for a checkout, and print an MCP config for it.
#
#   loogle-setup.sh <project-dir>
#
# Three steps, each skipped when its result is already there:
#   1. build Loogle at the commit .github/workflows/loogle-index.yml pins (LOOGLE_REPOSITORY,
#      LOOGLE_REV), with the project's toolchain, under $LOOGLE_HOME;
#   2. fetch the index for the project's pinned Mathlib with scripts/loogle-index-get.sh;
#   3. print, on stdout, an MCP config ({"mcpServers": {"loogle": ...}}) that starts
#      scripts/loogle_mcp.py with those two and the project directory, all as absolute paths.
#
# <project-dir> must already hold Mathlib's build outputs (`lake exe cache get`). Loogle and
# the index must match the project's toolchain and Mathlib, so run this again after a bump of
# either: the build and the fetch are then redone and the printed config names the new files.
# The config also names this script's own checkout, for scripts/loogle_mcp.py.
#
# Exit status: 0 with the config on stdout; 3 when no index is published for these pins;
# 1 on any other failure. Progress goes to stderr.
#
#   LOOGLE_HOME   where Loogle is built (default ~/.cache/epsiloneridani/loogle)
#   and the variables of scripts/loogle-index-get.sh, which this passes through.
set -euo pipefail

PROJECT_DIR="$(cd "${1:?usage: loogle-setup.sh <project-dir>}" && pwd)"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WORKFLOW="$HERE/../.github/workflows/loogle-index.yml"
LOOGLE_HOME="${LOOGLE_HOME:-${XDG_CACHE_HOME:-$HOME/.cache}/epsiloneridani/loogle}"

# The workflow is the one place the Loogle revision is written: an index is published under
# that commit, so the reader must build the same one.
pin() { sed -n "s/^  $1: *\([^ #]*\).*$/\1/p" "$WORKFLOW" | head -n 1; }
LOOGLE_REPOSITORY="$(pin LOOGLE_REPOSITORY)"
LOOGLE_REV="$(pin LOOGLE_REV)"
ROOT="$(pin ROOT_MODULE)"
case "$LOOGLE_REPOSITORY" in
  https://*) ;;
  *) echo "loogle-setup: no LOOGLE_REPOSITORY in $WORKFLOW" >&2; exit 1 ;;
esac
printf '%s' "$LOOGLE_REV" | grep -Eq '^[0-9a-f]{40}$' \
  || { echo "loogle-setup: no full LOOGLE_REV in $WORKFLOW" >&2; exit 1; }
printf '%s' "$ROOT" | grep -Eq '^[A-Za-z][A-Za-z0-9_.]*$' \
  || { echo "loogle-setup: no ROOT_MODULE in $WORKFLOW" >&2; exit 1; }

TOOLCHAIN="$(tr -d '[:space:]' < "$PROJECT_DIR/lean-toolchain")"
[ -n "$TOOLCHAIN" ] || { echo "loogle-setup: $PROJECT_DIR/lean-toolchain is empty" >&2; exit 1; }

# One build per (Loogle commit, toolchain): a Loogle built with another toolchain cannot read
# these oleans.
BUILD="$LOOGLE_HOME/${LOOGLE_REV:0:12}-$(printf '%s' "$TOOLCHAIN" | tr -c 'A-Za-z0-9._-' '_')"
BIN="$BUILD/.lake/build/bin/loogle"
if [ ! -x "$BIN" ]; then
  echo "loogle-setup: building Loogle ${LOOGLE_REV:0:12} with $TOOLCHAIN in $BUILD" >&2
  rm -rf "$BUILD"
  mkdir -p "$BUILD"
  git -C "$BUILD" init -q
  git -C "$BUILD" fetch -q --depth 1 "$LOOGLE_REPOSITORY" "$LOOGLE_REV"
  git -C "$BUILD" checkout -q --detach FETCH_HEAD
  [ "$(git -C "$BUILD" rev-parse HEAD)" = "$LOOGLE_REV" ] \
    || { echo "loogle-setup: fetched a commit other than $LOOGLE_REV" >&2; exit 1; }
  # The project's toolchain, not the one Loogle's own lean-toolchain names; and no shared
  # artifact cache, so the build does not depend on the caller's Lake settings.
  ( cd "$BUILD" && ELAN_TOOLCHAIN="$TOOLCHAIN" LAKE_ARTIFACT_CACHE=false lake build loogle ) >&2
  [ -x "$BIN" ] || { echo "loogle-setup: the build produced no $BIN" >&2; exit 1; }
fi

rc=0
INDEX="$(bash "$HERE/loogle-index-get.sh" "$PROJECT_DIR" "$LOOGLE_REV" "$ROOT")" || rc=$?
[ "$rc" = 0 ] || exit "$rc"

# Resolved here, where the toolchain is on PATH: the server may be started without it.
LEAN_LIB="$(cd "$PROJECT_DIR" && lean --print-libdir)"
[ -d "$LEAN_LIB" ] || { echo "loogle-setup: no toolchain library at $LEAN_LIB" >&2; exit 1; }
PYTHON="$(command -v python3)"
"$PYTHON" - "$PYTHON" "$HERE/loogle_mcp.py" "$BIN" "$INDEX" "$PROJECT_DIR" "$ROOT" "$LEAN_LIB" <<'PY'
import json, sys
python, server, loogle, index, project, root, lean_lib = sys.argv[1:]
print(json.dumps({"mcpServers": {"loogle": {
    "command": python,
    "args": [server, "--loogle", loogle, "--index", index, "--project", project,
             "--lean-lib", lean_lib, "--module", root],
}}}, indent=2))
PY
