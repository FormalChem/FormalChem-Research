#!/usr/bin/env bash
set -euo pipefail
cd "$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
base=attempts/Conjectures/W4_PerdewSunNewTools
track=$base/stage5_track_5c_lean_1100
export PATH="$HOME/.elan/bin:$PATH" LEAN_PATH="$PWD/$track/bench${LEAN_PATH:+:$LEAN_PATH}"
export CRNT_BUILD_SLOTS=8 CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=2
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
for file in "$track"/bench/*.lean; do
  name=$(basename "$file" .lean)
  log=$track/logs/legacy_$name
  bash "$base/lean/verify_all.sh" --scan-only "$file" > "$log.scan.log"
  if [[ ! -s ${file%.lean}.olean || $file -nt ${file%.lean}.olean ]]; then
    /usr/bin/time -v -o "$log.time.log" ./scripts/build_queue.sh lake env lean -DwarningAsError=true \
      -R "$track/bench" -o "${file%.lean}.olean" "$file" > "$log.log" 2>&1
  fi
  mapfile -t decls < <(awk '/^theorem / {print $2}' "$file")
  : > "$log.audit.log"
  for ((i=0;i<${#decls[@]};i+=32)); do
    ./scripts/verify_axioms.sh "$name" "${decls[@]:i:32}" >> "$log.audit.log" 2>&1
  done
  tail -1 "$log.audit.log"
done
