#!/usr/bin/env bash
# lake-cache-get.sh — restore EpsilonEridani's OWN root-package oleans from the public Lake
# artifact cache, factored out of .github/workflows/pr-build.yml so ci.yml can use the
# same logic. Both callers want identical final semantics: a clean whole cache, or none at all.
#
# Usage: bash scripts/lake-cache-get.sh <project-dir>
#
# Reads PUBLIC_ARTIFACT_ENDPOINT / PUBLIC_REVISION_ENDPOINT from the environment (the
# LAKE_CACHE_*_PUBLIC repo variables), defaulting to the public cache both this project's CI and
# its contributors read. The defaults exist so a contributor can run this from a checkout with no
# setup: the endpoints are public, anonymous and not secret. CI still passes them explicitly, and
# reaches this script only when those repo variables are set, so the defaults never decide what CI
# does. Expects LAKE_CACHE_DIR to be <project-dir>/.lake/cache.
# On an unclean outcome it discards the cache and appends the LAKE_* disable lines to
# $GITHUB_ENV, so the caller's build proceeds exactly as if the cache were switched off.
#
# Anonymous GETs against the bucket's public prefixes (the same S3 host the trusted upload
# writes to, but with no key: the bucket policy allows anonymous reads and answers a missing
# revision map with 404, which Lake needs in order to backtrack).
# Looks up the root-package oleans for the checkout's revision --
# backtracking up to LAKE_CACHE_MAX_REVS revisions from HEAD (default 100; 0 means the complete
# available history), and unpacks them into $LAKE_CACHE_DIR. This is trusted, publisher-built
# data: no token is in reach and no PR code runs (the caller attests the declarative lakefile
# first). Mathlib's oleans are NOT here; they come from `lake exe cache get`.
#
# Callers choose the limit, because only they know whether a walk can pay. The search stops as
# soon as a lookup succeeds, so where a hit is likely it reads only the few revisions between
# HEAD and a published one. Size it generously otherwise: overrunning the limit is reported as
# a total miss, and a total miss costs a full recompile, far dearer than the extra requests a
# longer walk would have made. `1` asks about HEAD alone and never walks.
#
# A TOTAL miss is non-fatal: the build just recompiles from scratch, as when the cache is off.
# A PARTIAL fetch is non-fatal too, but must not reach the offline build. Since v4.34.0-rc1,
# Lake downloads to temporary files, verifies their hashes, atomically installs only valid
# artifacts, and returns failure when any transfer fails. A retry over the same cache therefore
# preserves verified artifacts and fetches only those still missing. If every attempt fails, we
# discard the partial cache before the build so its final behavior remains exactly the same as
# when the cache is switched off. See https://github.com/leanprover/lean4/pull/14651 and
# https://github.com/eic/EpsilonEridani/issues/2062.
set -euo pipefail

PROJECT_DIR="${1:?usage: lake-cache-get.sh <project-dir>}"
PUBLIC_ARTIFACT_ENDPOINT="${PUBLIC_ARTIFACT_ENDPOINT:-https://s3-central.nrp-nautilus.io/epsiloneridani-cache/artifacts}"
PUBLIC_REVISION_ENDPOINT="${PUBLIC_REVISION_ENDPOINT:-https://s3-central.nrp-nautilus.io/epsiloneridani-cache/revisions}"
LAKE_CACHE_MAX_REVS="${LAKE_CACHE_MAX_REVS:-100}"
case "$LAKE_CACHE_MAX_REVS" in
  ''|*[!0-9]*) echo "::error::LAKE_CACHE_MAX_REVS must be a natural number"; exit 1 ;;
esac

# Define the public read service in a Lake system config and select it with `--service`
# (the env-var form of endpoint config is deprecated). Anonymous GETs, so no key here.
CFG="${RUNNER_TEMP:-/tmp}/lake-cache.toml"
cat > "$CFG" <<TOML
cache.defaultService = "epsiloneridani-public"
[[cache.service]]
name = "epsiloneridani-public"
kind = "s3"
artifactEndpoint = "$PUBLIC_ARTIFACT_ENDPOINT"
revisionEndpoint = "$PUBLIC_REVISION_ENDPOINT"
TOML

# Stalled transfers. Lake's curl calls set no timeout of their own, so a connection that stops
# delivering data holds `lake cache get` until the peer or the network resets it: on 2026-11-30/12-01
# single fetches from GitHub-hosted runners to the public bucket sat 95 minutes before curl exited 56
# ("Failure when receiving data from the peer"), then the next attempt finished in seconds. Lake runs
# the program named by $CURL (Lake/Util/Url.lean, `Internal.getCurl`), so wrap curl with limits that
# apply to every transfer Lake starts, including each URL of its parallel `-Z --config` batch:
# give up on a connection that is not established within LAKE_CACHE_CONNECT_TIMEOUT seconds, or on
# a transfer slower than LAKE_CACHE_SPEED_LIMIT bytes/s for LAKE_CACHE_SPEED_TIME seconds, or on one
# still running after LAKE_CACHE_TRANSFER_SECONDS. curl reports each as a timeout, which Lake's own
# `--retry 3` retries. LAKE_CACHE_ATTEMPT_SECONDS bounds each whole attempt: an attempt that
# overruns it is killed (with its curl children, which `timeout` signals as one process group) and
# treated like any other unclean one, keeping the artifacts it already verified. This deadline is
# what actually ended the stalls seen on 2026-12-01: attempts went silent after their last
# download for the full 600 s it then allowed, while the next attempt finished in a second, so a
# healthy attempt needs seconds and 180 s is ample. Just before stopping an attempt the script
# lists the lake and curl processes still running, to show which of them was waiting.
for var in LAKE_CACHE_CONNECT_TIMEOUT LAKE_CACHE_SPEED_LIMIT LAKE_CACHE_SPEED_TIME LAKE_CACHE_TRANSFER_SECONDS LAKE_CACHE_ATTEMPT_SECONDS; do
  case "${!var:-x}" in
    x) ;;
    ''|*[!0-9]*|0) echo "::error::$var must be a positive integer"; exit 1 ;;
  esac
done
LAKE_CACHE_CONNECT_TIMEOUT="${LAKE_CACHE_CONNECT_TIMEOUT:-15}"
LAKE_CACHE_SPEED_LIMIT="${LAKE_CACHE_SPEED_LIMIT:-1024}"
LAKE_CACHE_SPEED_TIME="${LAKE_CACHE_SPEED_TIME:-60}"
LAKE_CACHE_TRANSFER_SECONDS="${LAKE_CACHE_TRANSFER_SECONDS:-120}"
LAKE_CACHE_ATTEMPT_SECONDS="${LAKE_CACHE_ATTEMPT_SECONDS:-180}"
REAL_CURL="$(command -v "${CURL:-curl}")" || { echo "::error::lake-cache-get: curl not found"; exit 1; }
CURL_WRAPPER="${RUNNER_TEMP:-/tmp}/lake-cache-curl"
{
  echo '#!/usr/bin/env bash'
  printf 'exec %q --connect-timeout %s --speed-limit %s --speed-time %s --max-time %s "$@"\n' \
    "$REAL_CURL" "$LAKE_CACHE_CONNECT_TIMEOUT" "$LAKE_CACHE_SPEED_LIMIT" "$LAKE_CACHE_SPEED_TIME" \
    "$LAKE_CACHE_TRANSFER_SECONDS"
} > "$CURL_WRAPPER"
chmod +x "$CURL_WRAPPER"

# Discarding the cache must never fail. A plain `rm -rf` on a directory that Lake's stragglers
# are still writing into exits 1 with "Directory not empty", and under `set -e` that killed the
# whole build, which is worse than the partial cache it was clearing. Rename first (atomic,
# and unaffected by concurrent writes under the old path), then delete the renamed copy
# best-effort. What matters for correctness is only that the cache PATH is empty for the next
# attempt, not that the bytes are reclaimed promptly.
discard_cache() {
  local d="$PROJECT_DIR/.lake/cache"
  [ -e "$d" ] || return 0
  if mv "$d" "$d.discard.$$" 2>/dev/null; then
    rm -rf "$d.discard.$$" 2>/dev/null || true
  else
    rm -rf "$d" 2>/dev/null || true
  fi
  return 0
}

# Lake v4.34.0-rc1 and later correctly return failure when any transfer, lookup, or hash check
# fails. Successful artifacts have already been verified and atomically installed, so they are
# safe to retain for the next attempt.
# A revision with no cached build at all is deterministic: retrying cannot change it, and there
# is nothing partial to discard.
MISS_RE='no outputs found'
# Three attempts are enough now that each retry fetches only artifacts still missing rather than
# throwing away and redownloading the whole cache.
ATTEMPTS=3
clean=0
for attempt in $(seq 1 $ATTEMPTS); do
  LOG="${RUNNER_TEMP:-/tmp}/cache-get-$attempt.log"
  rc=0
  started=$SECONDS
  # Diagnostics for an attempt about to be stopped; killed unused when the attempt ends in time.
  # The trap takes the sleep down with the watcher, so no orphan keeps this step's output open.
  ( trap 'kill "$nap" 2>/dev/null; exit 0' TERM
    sleep "$(( LAKE_CACHE_ATTEMPT_SECONDS > 5 ? LAKE_CACHE_ATTEMPT_SECONDS - 5 : 0 ))" & nap=$!
    wait "$nap"
    echo "processes still running in lake cache get attempt $attempt:"
    ps -eo pid,ppid,etime,stat,args 2>/dev/null | grep -E '[l]ake cache|[c]url' || true ) &
  watcher=$!
  ( cd "$PROJECT_DIR" && CURL="$CURL_WRAPPER" LAKE_CONFIG="$CFG" \
      timeout --kill-after=30 "$LAKE_CACHE_ATTEMPT_SECONDS" \
      lake cache get --service epsiloneridani-public \
      --repo eic/EpsilonEridani --max-revs="$LAKE_CACHE_MAX_REVS" ) > "$LOG" 2>&1 || rc=$?
  kill "$watcher" 2>/dev/null || true
  wait "$watcher" 2>/dev/null || true
  cat "$LOG"
  if [ "$rc" = 124 ] || [ "$rc" = 137 ]; then
    echo "::warning::lake cache get attempt $attempt of $ATTEMPTS exceeded ${LAKE_CACHE_ATTEMPT_SECONDS}s and was stopped"
  fi
  echo "lake cache get attempt $attempt: exit $rc after $((SECONDS - started))s"
  if [ "$rc" = 0 ]; then clean=1; break; fi
  if grep -qE "$MISS_RE" "$LOG"; then break; fi
  # `[ ... ] && sleep` would abort the script under `bash -e` on the last attempt, when the
  # test is false and the whole list returns nonzero. Use a plain `if`.
  if [ "$attempt" != "$ATTEMPTS" ]; then
    echo "::notice::lake cache get attempt $attempt of $ATTEMPTS did not complete cleanly; retaining verified artifacts and retrying missing ones"
    # Give a transient connection failure a brief backoff. Lake has waited for curl to exit and
    # has removed or left uninstalled any invalid temporary artifacts before returning.
    sleep 2
  fi
done

if [ "$clean" != 1 ]; then
  # Purge on ANY unclean outcome, not just a recognised download failure: an earlier attempt may
  # have written mappings whose artifacts never arrived, and the last attempt's log alone does
  # not witness that. A cache the build cannot fully resolve is worse than none, because each
  # unresolvable entry becomes a build failure rather than a rebuild under `--iofail`.
  # Discarding it restores the no-cache path exactly.
  echo "::warning::lake cache get did not complete cleanly; discarding the cache and building EpsilonEridani/ from scratch"
  discard_cache
  # Empty is NOT off: Lake parses an empty LAKE_ARTIFACT_CACHE as "unspecified" and then defaults
  # artifact-cache reads to true, and an empty LAKE_CACHE_DIR falls back to the workspace's own
  # .lake/cache. Say false explicitly rather than relying on the directory above having just been
  # deleted.
  {
    echo "LAKE_ARTIFACT_CACHE=false"
    echo "LAKE_RESTORE_ARTIFACTS=false"
    echo "LAKE_CACHE_DIR="
  } >> "${GITHUB_ENV:-/dev/null}"
fi
