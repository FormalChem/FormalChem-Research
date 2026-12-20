#!/usr/bin/env bash
set -euo pipefail
root=$(pwd -P)
src="$root/studies/refined-bmv-d3-m5/workspaces/lean_alln"
obj="$src/.olean_alln"
mkdir -p "$obj"
export LEAN_PATH="$obj:$src/../lean/.olean_ew" TMPDIR="$obj" PYTHONDONTWRITEBYTECODE=1
export CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
./scripts/build_queue.sh python3 -B "$src/kernel_samples.py"
./scripts/build_queue.sh python3 -B "$src/box_sample.py"
full_path=$(./scripts/build_queue.sh lake env printenv LEAN_PATH)
modules=()
build() {
  local m=$1 tag=$2 method=$3 input="$obj/$1.lean"
  [[ ! -f "$src/$m.lean" ]] || input="$src/$m.lean"
  local cmd=(lean)
  [[ $method != lake ]] || cmd=(lake env lean)
  if [[ $m == Rectangle* || $m == BoxJetInputs || $m == BoxFullSample ]]; then cmd+=(-Dprofiler=true); fi
  LEAN_PATH="$full_path" systemd-run --user --scope -q -p MemoryMax=5G -p MemorySwapMax=0 \
    ./scripts/build_queue.sh python3 -B "$src/limit_rss.py" /usr/bin/time -f 'wall=%e rss_kib=%M exit=%x' \
    "${cmd[@]}" -M4600 -o "$obj/$m.olean" "$input" > "$obj/$tag.log" 2>&1
  modules+=("$m")
}
build OrderedKernelProbe OrderedKernelProbe-build direct
for n in 1 2 3 6 8 10 14; do build "Ordered$n" "final-ordered-$n" lake; done
for m in BoxSample StripSample; do build "$m" "$m" lake; done
for i in 0 1 2 3 4 5 6 7 9 10; do m="RectangleAnchor$i"; build "$m" "$m" lake; done
for f in "$obj"/RectangleGroup[0-9]*.lean; do m=$(basename "$f" .lean); build "$m" "$m" lake; done
build RectangleTotal RectangleTotal lake
build UniformKernelProbe UniformKernelProbe direct
for f in "$obj"/UniformAxis[0-9]*.lean; do m=$(basename "$f" .lean); build "$m" "$m" direct; done
for m in BoxKernelProbe BoxJetInputs; do build "$m" "$m" direct; done
for f in "$obj"/BoxJetCheck[0-9]*.lean "$obj"/BoxContraction[0-9]*.lean; do
  m=$(basename "$f" .lean); build "$m" "$m" direct
done
build BoxFullSample BoxFullSample direct
for m in "${modules[@]}"; do
  ALLN_RSS_LIMIT_MIB=7970 systemd-run --user --scope -q -p MemoryMax=5G -p MemorySwapMax=0 \
    python3 -B "$src/limit_rss.py" bash "$src/audit.sh" "$m" 2>&1 | tee "$obj/audit-$m.log"
done
python3 -B "$src/benchmark_plan.py"
python3 -B "$src/capture_verification.py"
