#!/usr/bin/env bash
# Shared by the scripts that read the public Lake cache bucket (scripts/lake-cache-get.sh and
# scripts/loogle-index-get.sh). Source it; it defines functions and runs nothing.

# Default the two public read endpoints. They are anonymous and not secret, so a contributor can
# run either script from a checkout with no setup; CI passes them explicitly.
lake_cache_public_endpoints() {
  PUBLIC_ARTIFACT_ENDPOINT="${PUBLIC_ARTIFACT_ENDPOINT:-https://s3-central.nrp-nautilus.io/epsiloneridani-cache/artifacts}"
  PUBLIC_REVISION_ENDPOINT="${PUBLIC_REVISION_ENDPOINT:-https://s3-central.nrp-nautilus.io/epsiloneridani-cache/revisions}"
}

# lake_cache_write_config <file>: a Lake system config that defines the public read service
# `epsiloneridani-public`, selected with `--service` (the env-var form of endpoint config is
# deprecated). Anonymous GETs, so no key here.
lake_cache_write_config() {
  cat > "$1" <<TOML
cache.defaultService = "epsiloneridani-public"
[[cache.service]]
name = "epsiloneridani-public"
kind = "s3"
artifactEndpoint = "$PUBLIC_ARTIFACT_ENDPOINT"
revisionEndpoint = "$PUBLIC_REVISION_ENDPOINT"
TOML
}

# lake_cache_curl_wrapper <file> <caller name>: validate and default the LAKE_CACHE_* limits,
# then write a curl wrapper that applies them, for Lake to run as $CURL. A caller that moves
# larger objects sets its own LAKE_CACHE_TRANSFER_SECONDS / LAKE_CACHE_ATTEMPT_SECONDS defaults
# before calling. Why the limits exist is explained in scripts/lake-cache-get.sh.
lake_cache_curl_wrapper() {
  local var real_curl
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
  real_curl="$(command -v "${CURL:-curl}")" || { echo "::error::$2: curl not found"; exit 1; }
  {
    echo '#!/usr/bin/env bash'
    printf 'exec %q --connect-timeout %s --speed-limit %s --speed-time %s --max-time %s "$@"\n' \
      "$real_curl" "$LAKE_CACHE_CONNECT_TIMEOUT" "$LAKE_CACHE_SPEED_LIMIT" "$LAKE_CACHE_SPEED_TIME" \
      "$LAKE_CACHE_TRANSFER_SECONDS"
  } > "$1"
  chmod +x "$1"
}
