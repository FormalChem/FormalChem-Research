#!/usr/bin/env bash
set -euo pipefail
cd "$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"
base=attempts/Conjectures/W4_PerdewSunNewTools
track=$base/stage5_track_5c_lean_1100
export PATH="$HOME/.elan/bin:$PATH" LEAN_PATH="$PWD/$track/proto${LEAN_PATH:+:$LEAN_PATH}"
export CRNT_BUILD_SLOTS=8 CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=2
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
for name in "$@"; do
  src=$track/proto/$name.lean
  log=$track/logs/$name
  bash "$base/lean/verify_all.sh" --scan-only "$src" > "$log.scan.log"
  if [[ ${AUDIT_ONLY:-0} != 1 ]]; then
  /usr/bin/time -v -o "$log.time.log" ./scripts/build_queue.sh lake env lean -DwarningAsError=true \
    -R "$track/proto" -o "$track/proto/$name.olean" "$src" > "$log.log" 2>&1 || {
    head -150 "$log.log"; exit 1; }
  grep -E 'Elapsed|Maximum resident' "$log.time.log"
  fi
  mapfile -t decls < <(python3 -B - "$src" <<'PY'
import re,sys
ns=[]
for line in open(sys.argv[1]):
    if m:=re.match(r'namespace (\S+)',line): ns.append(m[1])
    if re.match('end [^ ]',line) and ns: ns.pop()
    if m:=re.match(r'theorem (\S+)',line): print('.'.join(ns+[m[1]]))
PY
  )
  if (( ${#decls[@]} )); then
    : > "$log.audit.log"
    for (( i=0; i<${#decls[@]}; i+=32 )); do
      ./scripts/verify_axioms.sh "$name" "${decls[@]:i:32}" >> "$log.audit.log" 2>&1 || {
        tail -50 "$log.audit.log"; exit 1; }
      tail -1 "$log.audit.log"
    done
  fi
done
