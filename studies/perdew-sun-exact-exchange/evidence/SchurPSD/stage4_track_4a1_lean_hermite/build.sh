#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
cd "$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
base=attempts/Conjectures/W4_PerdewSunNewTools
work=$base/stage4_track_4a1_lean_hermite/.work
out=$work/lean_build
src=${HERMITE_SRC:-$work/src}
mkdir -p "$out"/PerdewSunSchurPSD
# All milestone builds in this checkout share one assigned CPU pair.
exec 8>"$work/compiler.lock"
flock 8
for dep in .lake/build/lib/lean/PerdewSunSchurPSD/*.olean; do
  [[ $dep == */M1Hermite* || -e "$out/PerdewSunSchurPSD/${dep##*/}" ]] || ln -sr "$dep" "$out/PerdewSunSchurPSD/"
done
export LEAN_PATH=$out:.lake/build/lib/lean
for dir in .lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH=$LEAN_PATH:$dir
done
module=${1:?module}
name=${2:-$module}
target=PerdewSunSchurPSD/$module
if [[ $module == audit ]]; then
  {
    echo 'import PerdewSunSchurPSD.M1MellinCertified'
    echo 'import PerdewSunSchurPSD.M1HermiteTaylor'
    echo 'import PerdewSunSchurPSD.M1HermiteCertCommon'
    for theorem in m1_gaussian_fallback_all_density_ennreal m1_gaussian_fallback_countable_trace; do
      echo "#check PerdewSunSchurPSD.$theorem"
      echo "#print axioms PerdewSunSchurPSD.$theorem"
    done
    echo '#print axioms PerdewSunSchurPSD.HermiteData.check'
    grep '^#print axioms ' "$src/PerdewSunSchurPSD/M1HermiteTaylor.lean"
  } > "$work/audit.in"
  args=(--stdin)
  input=$work/audit.in
else
  args=(-R "$src" -o "$out/$target.olean" "$src/$target.lean")
  input=/dev/null
fi
taskset -c 10-11 env CRNT_BUILD_SLOTS=8 CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=2 ./scripts/build_queue.sh \
  /usr/bin/time -v -o "$work/$name.time" timeout 299s stdbuf -oL -eL \
  lean -DwarningAsError=true "${args[@]}" <"$input" >"$work/$name.log" 2>&1 || {
  head -90 "$work/$name.log"; cat "$work/$name.time"; exit 1; }
tail -12 "$work/$name.log"
cat "$work/$name.time"
