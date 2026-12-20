#!/usr/bin/env bash
# The gate rejected every candidate. Fail closed on any putative formal module.
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../../../../.." && pwd)"
EVIDENCE_SCHUR="$REPO_ROOT/studies/perdew-sun-exact-exchange/evidence/SchurPSD"
cd "$REPO_ROOT"
track="$EVIDENCE_SCHUR/stage6_track_6b2_lean_1100"
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
export CRNT_BUILD_SLOTS=8 CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=2
case "${1:-}" in
  '') bash "$track/baseline.sh" ;;
  --after-live-baseline)
    grep -Fx 'PASS: total 402/402 across 34 modules' "$track/.work/baseline.log"
    grep -Fx 'PASS: locked baseline diff' "$track/.work/baseline.log"
    ;;
  *) exit 2 ;;
esac
python3 -B - "$track" "${1:-}" "$SCRIPT_DIR" <<'PY'
import sys
sys.path.insert(0,sys.argv[1])
from record import *
g=load(T/'PHASE0_GATE.json')
s=load(T/'summary.json')
if list((Path(sys.argv[3])/NS).rglob('*.lean')) or s['phase1']['modules'] or s['new_all_density_theorem']:
    raise SystemExit('unregistered certificate; a full build and independent verification are required')
if (s['verdict']!='FALLBACK_RETAINED' or g['verdict']!=s['verdict'] or
    s['baseline']['exit_code']!=0 or s['baseline']['commit']!=BASE or s['retained_exact']!=RECORD):
    raise SystemExit('inconsistent fallback evidence')
if [r['tier'] for r in g['tiers']]!=list(tiers) or g['caps']!=CAPS:
    raise SystemExit('incomplete tier coverage')
for row in g['tiers']:
    if row['decision']!='NO_GO' or row['within_cap']['wall_8slot_s']:
        raise SystemExit('reassess the gate')
    for k,cap in CAPS.items():
        if round(cap-row['projections'][k],6)!=row['headroom'][k]:
            raise SystemExit('inconsistent headroom')
for r in [*g['modules'], dict(s['phase2']['measured'],audit=s['phase2']['audit'])]:
    n=r['module']
    allowed={'propext'} if kind(n) else {'propext','Classical.choice','Quot.sound'}
    if r['exit'] or not r['observations'] or r['RssAnon_bytes']>=CAPS['RssAnon_bytes']:
        raise SystemExit('bad measurement '+n)
    if (sum(a['checked'] for a in r['audit'])!=r['public_theorems'] or
        not all(a['passed'] and set(a['axioms'])<=allowed for a in r['audit'])):
        raise SystemExit('incomplete declaration audit '+n)
rows=g['modules']
if metrics(rows)!= {key:g['observed'][key] for key in metrics(rows)}:
    raise SystemExit('recorded totals do not agree')
if sys.argv[2]=='--after-live-baseline':
    if not list(OUT.glob('*.olean')) and list(W.glob('objects-*')):
        print('archived probe objects found in .work/objects-*; run bash', T/'replay.sh', 'before --after-live-baseline', file=sys.stderr)
        sys.exit(3)
    ns=expected()+['PanelTile']
    if [r['module'] for r in rows]!=ns[:-1] or set(complete())!=set(ns):
        raise SystemExit('probe registration')
    verify(ns)
    if [module(n) for n in ns[:-1]]!=rows:
        raise SystemExit('measurement mismatch')
    observed=metrics([module(n) for n in ns])
    observed['distributed_lean_source_bytes']=sum(p.stat().st_size for p in T.rglob('*.lean') if W not in p.parents)
    if observed!=s['probe_totals']:
        raise SystemExit('probe totals mismatch')
    if s['phase2']['audit']!=batches('PanelTile'):
        raise SystemExit('panel audit mismatch')
    for row in g['tiers']:
        if tier_record(row['tier'],g['reroot'],row['projections']['RssAnon_bytes'])!=row:
            raise SystemExit('projection mismatch')
print('FALLBACK_RETAINED; formal certificate modules=0; all-density bound='+RECORD)
PY
