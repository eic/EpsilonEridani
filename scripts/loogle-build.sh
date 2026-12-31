#!/usr/bin/env bash
# Build Loogle at one commit with one toolchain. The one build both ends of the index use:
# .github/workflows/loogle-index.yml writes an index with it, scripts/loogle-setup.sh reads
# the index with it, and a Loogle built otherwise may not read what this one wrote.
#
#   LOOGLE_REPOSITORY=<url> LOOGLE_REV=<40-digit commit> loogle-build.sh <dest> <toolchain>
#
# <dest> is created, and replaced if it exists; the binary is <dest>/.lake/build/bin/loogle.
# <toolchain> is the elan name of the toolchain whose oleans the index is of (the content of
# the project's lean-toolchain), not the one Loogle's own lean-toolchain names. Loogle has no
# dependencies, so this builds Loogle alone. All output goes to stderr.
set -euo pipefail

DEST="${1:?usage: loogle-build.sh <dest> <toolchain>}"
TOOLCHAIN="${2:?usage: loogle-build.sh <dest> <toolchain>}"
: "${LOOGLE_REPOSITORY:?loogle-build: LOOGLE_REPOSITORY is not set}"
: "${LOOGLE_REV:?loogle-build: LOOGLE_REV is not set}"

rm -rf "$DEST"
mkdir -p "$DEST"
{
  git -C "$DEST" init -q
  git -C "$DEST" fetch -q --depth 1 "$LOOGLE_REPOSITORY" "$LOOGLE_REV"
  git -C "$DEST" checkout -q --detach FETCH_HEAD
  [ "$(git -C "$DEST" rev-parse HEAD)" = "$LOOGLE_REV" ] \
    || { echo "loogle-build: fetched a commit other than $LOOGLE_REV"; exit 1; }
  # No shared artifact cache, so the build does not depend on the caller's Lake settings.
  ( cd "$DEST" && ELAN_TOOLCHAIN="$TOOLCHAIN" LAKE_ARTIFACT_CACHE=false lake build loogle )
  [ -x "$DEST/.lake/build/bin/loogle" ] \
    || { echo "loogle-build: the build produced no $DEST/.lake/build/bin/loogle"; exit 1; }
} >&2
