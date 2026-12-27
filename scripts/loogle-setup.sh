#!/usr/bin/env bash
# Set up Loogle over the published index for a checkout, and print an MCP config for it.
#
#   loogle-setup.sh <project-dir>
#
# Three steps, each skipped when its result is already there:
#   1. build Loogle at the commit .github/workflows/loogle-index.yml pins (LOOGLE_REPOSITORY,
#      LOOGLE_REV), with the project's toolchain, under $LOOGLE_HOME, with
#      scripts/loogle-build.sh;
#   2. fetch the index for the project's pinned Mathlib with scripts/loogle-index-get.sh;
#   3. print, on stdout, an MCP config ({"mcpServers": {"loogle": ...}}) that starts
#      scripts/loogle_mcp.py with those two and the project directory, all as absolute paths.
#
# <project-dir> must already hold Mathlib's build outputs (`lake exe cache get`). The index
# must match the project's Mathlib and toolchain, and Loogle its toolchain and the workflow's
# LOOGLE_REV, so run this again after a Mathlib or toolchain bump or a change of LOOGLE_REV.
# The fetch is then redone; the build is redone only when the toolchain or LOOGLE_REV changed.
# The printed config names the new files.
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
# The naming contract's own rules for the two, the ones the fetch below applies.
python3 "$HERE/loogle_index.py" scope "$LOOGLE_REV" "$ROOT" > /dev/null \
  || { echo "loogle-setup: no usable LOOGLE_REV and ROOT_MODULE in $WORKFLOW" >&2; exit 1; }

TOOLCHAIN="$(tr -d '[:space:]' < "$PROJECT_DIR/lean-toolchain")"
[ -n "$TOOLCHAIN" ] || { echo "loogle-setup: $PROJECT_DIR/lean-toolchain is empty" >&2; exit 1; }

# One build per (Loogle commit, toolchain): a Loogle built with another toolchain cannot read
# these oleans.
BUILD="$LOOGLE_HOME/${LOOGLE_REV:0:12}-$(printf '%s' "$TOOLCHAIN" | tr -c 'A-Za-z0-9._-' '_')"
BIN="$BUILD/.lake/build/bin/loogle"
if [ ! -x "$BIN" ]; then
  echo "loogle-setup: building Loogle ${LOOGLE_REV:0:12} with $TOOLCHAIN in $BUILD" >&2
  LOOGLE_REPOSITORY="$LOOGLE_REPOSITORY" LOOGLE_REV="$LOOGLE_REV" \
    bash "$HERE/loogle-build.sh" "$BUILD" "$TOOLCHAIN"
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
