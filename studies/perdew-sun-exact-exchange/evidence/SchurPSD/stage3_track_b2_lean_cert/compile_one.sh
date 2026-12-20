#!/usr/bin/env bash
# Inside scripts/build_queue.sh. The caller supplies a module basename.
set -euo pipefail
base=$(cd "$(dirname "$0")" && pwd)
work="$base/.work"
if [[ "${B2_REPLAY:-0}" == 1 ]]; then work+="/replay"; fi
out="$work/PerdewSunSchurPSD"
mkdir -p "$out"
export LC_ALL=C
export TMPDIR="$work"
if [[ ! -s "$work/path" ]]; then lake env printenv LEAN_PATH > "$work/path"; fi
export LEAN_PATH="$work:$(cat "$work/path")"
# Numeric shards stay below 4.5 GiB. The analytic modules import the full Mathlib.
limit=4650000
case "$1" in M1MellinCertDataAPI|M1MellinCertDataGaussianReal|M1MellinCertified) limit=8900000;; esac
log="$work/$1"
src="$base/../lean/PerdewSunSchurPSD/$1.lean"
for obj in .lake/build/lib/lean/PerdewSunSchurPSD/{SchurPSDDuality,M1AllDensityMaster,M1MellinAPI,M1ContactBridge}.olean; do
    [[ -f "$obj" ]] || continue
    if [[ ! -e "$out/${obj##*/}" ]]; then ln -s "$PWD/$obj" "$out/"; fi
done
/usr/bin/time -v -o "$log.time" lean -DwarningAsError=true -o "$out/$1.olean" "$src" > "$log.log" 2>&1 &
pid=$!
while kill -0 "$pid" 2>/dev/null; do
    for child in $(cat "/proc/$pid/task/$pid/children" 2>/dev/null); do
        rss=$(awk '/VmRSS:/{print $2}' "/proc/$child/status" 2>/dev/null || true)
        if (( rss > limit )); then
            printf 'RSS limit %s KiB\n' "$rss" >&2
            kill -TERM "$child"
        fi
    done
    sleep 0.25
done
rc=0
wait "$pid" || rc=$?
cat "$log.log"
grep -E 'Elapsed|Maximum resident|Exit status' "$log.time"
exit "$rc"
