#!/usr/bin/env bash
# Both modes require Mathlib, lean/.olean_ew and lean_phase5_r3/.olean_r3.
# On a clean checkout, use --full (default) to rebuild all R5 modules.
# --finalize requires fresh, prebuilt .olean_r5/*.olean from the queued build.
# It rebuilds CertifiedRows, Phase5R5Master and Phase5R5Spec before auditing.
# Untracked batch logs in logs/ are optional and used only for wall/RSS summaries.
set -euo pipefail
mode=${1:---full}
case "$mode" in --full|--finalize) ;; *) echo 'usage: verify.sh [--full|--finalize]' >&2; exit 2;; esac
src=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)
# --- repository location and harness preflight (cwd- and git-independent) ---
SCRIPT_DIR="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P)"
ROOT="$(cd -- "$SCRIPT_DIR/../../../.." && pwd -P)"
cd "$ROOT"
_missing=""
for _h in scripts/build_queue.sh scripts/verify_axioms.sh; do
  [ -f "$ROOT/$_h" ] || _missing="$_missing $_h"
done
if [ -n "$_missing" ]; then
  echo "error: this standalone verification workspace requires the project build harness," >&2
  echo "       which is not bundled in this archive. Missing:$_missing" >&2
  echo "       The Lean sources are preserved verbatim; see README.md ('Repository layout and build scope')." >&2
  exit 2
fi
r=studies/refined-bmv-d3-m5/workspaces/lean_phase5_r5
base=${r%/*}
obj=$r/.olean_r5
shared=$base/lean_phase5_r3/.olean_r3
source "$base"/lean_alln_master/verify_source.sh
export PATH="$HOME/.elan/bin:$PATH" PYTHONDONTWRITEBYTECODE=1
export CRNT_BUILD_SLOTS=3 CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=1
mkdir -p "$obj"
export TMPDIR="$PWD/$obj"
deadline=$(( $(date +%s) + 43200 ))
tags=(311 221 212 113_1_8_212 113_1_014 122_1_212 122_3_2_032 131_2_3_221 131_6_041)
run() {
  local remain=$(( deadline - $(date +%s) ))
  ((remain > 0)) || exit 124
  timeout "$remain" "$r/run_lean.sh" "$@"
}
audits=()
audit() {
  local module=$1 ns=RefinedBMV.Phase5R5
  shift
  local names=()
  for th in "$@"; do names+=("$ns.$th=$ns.Spec.$th"); done
  audits+=("$module ${names[*]}")
}
main() {
  echo "[phase5r5] $(date -u +%FT%TZ) $mode"
  echo "toolchain=$(cat lean-toolchain)"
  scan_lean_sources "$r"
  echo "[phase5r5] production Lean sources"
  find "$r" -maxdepth 1 -type f -name '*.lean' -printf '%s\n' |
    awk '{bytes+=$1} END {printf "modules=%d source_bytes=%d\n",NR,bytes}'
  echo '[phase5r5] source SHA-256'
  sha256sum "$r"/*.lean "$r"/*.py "$r"/*.sh
  if [[ $mode == --full ]]; then
    mkdir -p "$r/logs"
    run WordKernel AffinePoly SweepCorrectness BinaryEdgeStrict RadixSoundness SweepSmoke
    run NewtonChain PackedSweep AffineSource AffineReplay DirectProof DirectReplay ColumnCover
    run Schur Walk WalkBridge Homogeneous BinaryKernel BinaryData BinaryIdentity BinaryEdge
    run Border Donors Boundary BorderSymmetry StrictAlgebra MixedKernel SingularClosure
    run IdentityKernel Kronecker PolynomialCode SourceCode SignedWord SignedProof Recipes
    run "${tags[@]/#/AffineRow}" SourceIdentity Poles MixedPoles
    run "${tags[@]/#/Transfer}" SourceTransfer
    for tag in "${tags[@]}"; do
      if [[ -f $r/Rebase$tag.lean ]]; then run "Rebase$tag" "CheckIdentity$tag"; fi
      run "Identity$tag"
    done
    run SourceVerified
    python3 -B "$r"/build_columns.py --deadline "$deadline" "${tags[@]}"
    run QuarticTheorem
  else
    echo '[phase5r5] completed modules from the queued build'
    python3 -B - "$r" <<'PYLOG'
from pathlib import Path
import re
import sys

r=Path(sys.argv[1])
modules={}
pattern=re.compile(r'^([a-zA-Z0-9_]+) wall_s=([.0-9]+) rss_KiB=(\d+) exit=0$')
for log in sorted((r/'logs').rglob('*.log'), key=lambda f:f.stat().st_mtime_ns):
    if log.name=='initial_verification.log':
        continue
    for line in log.read_text().splitlines():
        m=pattern.fullmatch(line)
        if m and m[1] not in ('CertifiedRows','Phase5R5Master','Phase5R5Spec') and (r/(m[1]+'.lean')).is_file():
            modules[m[1]]=(line,float(m[2]),int(m[3]),log)
if not modules:
    print('[lean_phase5_r5] no usable batch records in logs/ (not tracked in git); skipping batch-log wall/RSS aggregation')
else:
    for key,(line,sec,rss,log) in sorted(modules.items()):
        print(line, 'record='+str(log))
    print('queued_modules=%d sum_module_wall_s=%.2f' %
          (len(modules),sum(rec[1] for rec in modules.values())))
    core=max(((rec[2],name) for name,rec in modules.items()
              if name != 'QuarticTheorem'), default=None)
    if core is not None:
        print('internal_peak_KiB=%d module=%s' % core)
    print('Previously attempted diagnostic runs and per-scope RSS samples are in logs/.')
PYLOG
    for f in "$r"/*.lean; do
      name=${f##*/}
      name=${name%.lean}
      case $name in CertifiedRows|Phase5R5Master|Phase5R5Spec) continue;; esac
      [[ -s $obj/$name.olean && $obj/$name.olean -nt $f ]] || {
        echo "[phase5r5] missing or stale module $name"; exit 1; }
    done
  fi
  run CertifiedRows
  run Phase5R5Master Phase5R5Spec
  audit Phase5R5Master quartic_d3_all_n_hermitian conjectureE_d3_all_n_quartic \
    conjectureL_d3_all_n_quartic conjectureL_d3_all_m_quartic \
    quartic_d3_continuum_hermitian target_r5_d3_quartic
  audit SourceVerified source_identity
  audit CertifiedRows certified_rows
  audit BinaryEdge binary_edge_posDef
  audit DirectReplay direct_sound
  audit RadixSoundness horner_append horner_merge horner_zero horner_drop_zero_high \
    packLE_mod_base packLE_div_base packLE_lt_pow signedDigit_mem signedDigit_lt_base laneCheck_sound
  audit BinaryEdgeStrict chain_nonneg chain_strict w1_constant_term_pos det_constant_term_pos \
    w1_pivot_strict det_pivot_strict
  audit AffinePoly polyVal_adv_aux polyVal_adv factor_nonneg polyVal_nonneg adv_nonneg
  audit SweepCorrectness sweep_sound row_sign
  timeout "$(( deadline - $(date +%s) ))" python3 -B "$r/audit_imports.py" "${audits[@]}"
  echo '[phase5r5] object SHA-256'
  sha256sum "$obj"/*.olean
  find "$obj" -maxdepth 1 -type f -name '*.olean' -printf '%s\n' |
    awk '{bytes+=$1} END {printf "objects=%d object_bytes=%d\n",NR,bytes}'
  size=$(du -sb "$obj" | cut -f1)
  r3=$(du -sb "$shared" | cut -f1)
  awk -v n="$size" -v s="$r3" 'BEGIN {
    printf "total_bytes=%d total_MiB=%.6f combined_bytes=%d combined_MiB=%.6f\n",n,n/1048576,n+s,(n+s)/1048576
    if(n>=120000000 || n+s>=135000000)exit 1
  }'
  echo "[phase5r5] complete $(date -u +%FT%TZ) driver_wall_s=$SECONDS"
}
main 2>&1 | relative_log -- "$r/verification.log"
