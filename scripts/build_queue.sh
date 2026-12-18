#!/usr/bin/env bash
set -euo pipefail
(( $# )) || { echo "Usage: $0 command [args...]" >&2; exit 2; }
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd -P)
slots=${CRNT_BUILD_SLOTS:-8}
locks=${CRNT_LOCK_DIR:-"$root/.lake/build-slots"}
for n in "$slots" "${CRNT_LAKE_JOBS:-1}" "${CRNT_LEAN_THREADS:-1}"; do
  [[ $n =~ ^[1-9][0-9]*$ ]] || { echo "Invalid concurrency count: $n" >&2; exit 2; }
done
export PYTHONDONTWRITEBYTECODE=1
if [[ -n ${CRNT_LAKE_JOBS:-} ]]; then export LAKE_JOBS=$CRNT_LAKE_JOBS; fi
if [[ -n ${CRNT_LEAN_THREADS:-} ]]; then export LEAN_NUM_THREADS=$CRNT_LEAN_THREADS; fi
if [[ ${CRNT_IN_QUEUE:-} == 1 ]]; then exec "$@"; fi
mkdir -p -- "$locks"
while true; do
  for ((i=0; i<slots; ++i)); do
    exec 9>>"$locks/$i.lock"
    if flock -n -E 75 9; then
      export CRNT_IN_QUEUE=1
      exec "$@"
    else
      status=$?
      (( status == 75 )) || exit "$status"
    fi
    exec 9>&-
  done
  sleep 0.2
done
