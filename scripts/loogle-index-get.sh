#!/usr/bin/env bash
# Fetch the Loogle index for a project's pinned Mathlib from the public Lake cache.
#
#   loogle-index-get.sh <project-dir> <loogle-commit> [<root-module>]
#
# Prints the path of the index file on success. The index is looked up by the Lake depHash of
# the root module's .olean (Mathlib by default), read from the .trace file beside it, so the
# dependency's build outputs must already be in place (`lake exe cache get`). That hash is what
# Loogle compares before reading an index: an index found this way is the one for exactly these
# oleans, on any branch at the same pins.
#
# Exit status: 0 with the path on stdout; 3 when no index is published for these pins (the
# caller runs Loogle without one, or not at all); 1 on any other failure. Run Loogle with
#   lake env loogle --module <root> --index-mode read --index-file "$(loogle-index-get.sh ...)"
# `read` refuses an index whose recorded depHash is not that of these oleans, so a stale index is
# an error at start; Lake's content hash catches damage in transit. Nothing checks the contents.
#
# The transfer itself is `lake cache get <map>`: Lake downloads the artifact the map names and
# checks its content hash. The index is loaded by Loogle without validation of its contents, so
# use only an endpoint whose writer you trust, as with the oleans.
set -euo pipefail

PROJECT_DIR="${1:?usage: loogle-index-get.sh <project-dir> <loogle-commit> [<root-module>]}"
LOOGLE_REV="${2:?usage: loogle-index-get.sh <project-dir> <loogle-commit> [<root-module>]}"
ROOT="${3:-Mathlib}"
PUBLIC_ARTIFACT_ENDPOINT="${PUBLIC_ARTIFACT_ENDPOINT:-https://s3-central.nrp-nautilus.io/epsiloneridani-cache/artifacts}"
PUBLIC_REVISION_ENDPOINT="${PUBLIC_REVISION_ENDPOINT:-https://s3-central.nrp-nautilus.io/epsiloneridani-cache/revisions}"
# Its own cache directory: the index must not land among a project's build outputs, where a
# later `lake cache stage` or clean-up would meet a file it does not expect.
LOOGLE_INDEX_DIR="${LOOGLE_INDEX_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}/epsiloneridani/loogle-index}"
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

# The root's package directory: Mathlib -> .lake/packages/mathlib, as Lake names it.
TRACE=""
for candidate in "$PROJECT_DIR"/.lake/packages/*/.lake/build/lib/lean/"$ROOT".trace \
                 "$PROJECT_DIR"/.lake/build/lib/lean/"$ROOT".trace; do
  [ -f "$candidate" ] && { TRACE="$candidate"; break; }
done
[ -n "$TRACE" ] || { echo "loogle-index-get: no build outputs for module $ROOT under $PROJECT_DIR" >&2; exit 1; }

KEY="$(python3 "$HERE/loogle_index.py" key "$TRACE")"
SCOPE="$(python3 "$HERE/loogle_index.py" scope "$LOOGLE_REV" "$ROOT")"
MAP_URL="$(python3 "$HERE/loogle_index.py" map-url "$PUBLIC_REVISION_ENDPOINT" "$SCOPE" "$KEY")"

code="$(curl -sS -o "$WORK/outputs.jsonl" -w '%{http_code}' --connect-timeout 15 --max-time 60 "$MAP_URL")" \
  || { echo "loogle-index-get: could not reach $MAP_URL" >&2; exit 1; }
case "$code" in
  200) ;;
  403|404) echo "loogle-index-get: no index published for $ROOT at depHash $KEY" >&2; exit 3 ;;
  *) echo "loogle-index-get: $MAP_URL answered HTTP $code" >&2; exit 1 ;;
esac

# Only a map of exactly the published shape is handed to Lake, and its key must be ours.
NAME="$(python3 - "$HERE" "$WORK/outputs.jsonl" "$KEY" <<'PY'
import json, pathlib, sys
sys.path.insert(0, sys.argv[1])
import loogle_index
text = pathlib.Path(sys.argv[2]).read_text(encoding="utf-8")
try:
    key, name = json.loads(text.splitlines()[1])
    if key != sys.argv[3] or text != loogle_index.map_text(key, name.removesuffix("." + loogle_index.EXTENSION)):
        raise ValueError("unexpected contents")
except (ValueError, IndexError, TypeError, AttributeError, loogle_index.Refused) as error:
    sys.exit(f"loogle-index-get: the published map is not an index map for this key: {error}")
print(name)
PY
)"

cat > "$WORK/lake-cache.toml" <<TOML
cache.defaultService = "epsiloneridani-public"
[[cache.service]]
name = "epsiloneridani-public"
kind = "s3"
artifactEndpoint = "$PUBLIC_ARTIFACT_ENDPOINT"
revisionEndpoint = "$PUBLIC_REVISION_ENDPOINT"
TOML

mkdir -p "$LOOGLE_INDEX_DIR"
( cd "$PROJECT_DIR" && LAKE_CONFIG="$WORK/lake-cache.toml" LAKE_CACHE_DIR="$LOOGLE_INDEX_DIR" \
    lake cache get "$WORK/outputs.jsonl" --service epsiloneridani-public --scope "$SCOPE" ) >&2 \
  || { echo "loogle-index-get: lake cache get failed" >&2; exit 1; }
INDEX="$LOOGLE_INDEX_DIR/artifacts/$NAME"
[ -s "$INDEX" ] || { echo "loogle-index-get: $INDEX was not downloaded" >&2; exit 1; }
printf '%s\n' "$INDEX"
