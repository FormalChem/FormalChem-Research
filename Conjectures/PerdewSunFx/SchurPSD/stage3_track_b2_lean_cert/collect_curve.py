"""Collect measured costs separately for offline verification and kernel builds."""
import json
import math
import re
from fractions import Fraction as F
from pathlib import Path

def point_residual():
    import numpy as np
    from compress_mellin import old
    z = json.loads((here/'low_5_5.json').read_text())
    def vector(key):
        return np.array([float(F(s)) for s in z[key]])
    t,u = .7,.6718
    mats,norm = old.design(vector('p'),vector('y'),np.array([t]),np.array([u]))
    value = t**3*(1-float(F(z['alpha']))*(1+t)*u)
    for b in z['blocks']:
        i = 'EY'.index(b['kind'])
        rows = np.array([[float(F(s)) for s in r] for r in b['factors']])*norm[i]
        value += t*t*old.modulation(b['mod'],t)*((rows.T@rows).ravel()@mats[i][:,0])
    h = lambda x: np.interp(x,vector('knots'),vector('h'))
    return dict(method='binary64 diagnostic at (0.7,0.6718), separate from kernel proof',
                lhs=value,rhs=h(u)+t**6*h(t*u),residual=value-h(u)-t**6*h(t*u))



here = Path(__file__).resolve().parent
work = here/'.work'
lean = here.parent/'lean'/'PerdewSunSchurPSD'


def collect(path):
    row = json.loads(path.read_text())
    text = '\n'.join(row.pop('reference'))
    row['continuum'] = row.pop('reference_exit')==0
    row['below_1_10'] = F(row['objective']) < F(110,100)
    row['below_1_093741'] = F(row['objective']) < F(1093741,10**6)
    if row['continuum']:
        if 'continuum certified C' in text:
            row['ref_exact_bound'] = re.search(r'exact upper objective (\S+)',text)[1]
            row['ref_ceiling'] = re.search('continuum certified C <= (.+)',text)[1]
        row['coverage_line'] = next(s for s in text.splitlines() if s.startswith('PASS covering'))
        for field in ['theta slabs','accepted panels','evaluated panels','accepted polynomial leaves',
                      'polynomial boxes visited','absolute-envelope leaves','final compact-cover leaves']:
            row[field.replace(' ','_')] = int(re.search(field+r' (\d+)',text).group(1))
        row['direct_cells'] = row.get('direct_cells',0)
        row['interpolation_node_visits'] = row['accepted_panels']*289
    return row


def timing(path):
    text = path.read_text()
    def field(pattern):
        return re.search(pattern+r' (\S+)',text)[1]
    clock = field(r'Elapsed .*?:')
    wall = sum(float(x)*60**i for i,x in enumerate(reversed(clock.split(':'))))
    return dict(wall_s=round(wall,2),user_s=float(field(r'User time \(seconds\):')),
                system_s=float(field(r'System time \(seconds\):')),
                rss_KiB=int(field(r'Maximum resident set size \(kbytes\):')),
                exit=int(field('Exit status:')))


def report():
    runs = sorted(work.glob('*_*.result.json'))
    rows = [collect(p) for p in runs if '_4_22_' in p.name or '_7_0_' in p.name or p.name.startswith('reference_')]
    times = {p.stem:timing(p) for p in sorted(work.glob('M1Mellin*.time')) if p.stat().st_size}
    audit = {}
    for p in sorted(work.glob('M1Mellin*.audit.log')):
        match = re.search(r'PASS: (\d+) declaration',p.read_text())
        if match: audit[p.name.split('.')[0]] = int(match[1])
    result = dict(toolchain='leanprover/lean4:v4.34.1',slots=2,cpu='10-17',workers=2,
                  budgets=dict(tier1_build_s=900,tier2_build_s=2700,shard_KiB=4718592),
                  measurement=dict(build='GNU time -v inside the queue, excluding queue wait',
                                   audit='GNU time -v outside verify_axioms.sh, including queue wait',
                                   numerical='Reference verifier uses directed binary64. These rows are offline evidence only.',
                                   objective='Exact rational upper bound with pi bounded above by 3.141592653589794',
                                   panels='Degree 16 in each coordinate, 289 evaluations per polynomial panel. Direct and envelope leaves are separate.'),
                  search=['compress_mellin.py 5 6 4 7 8 9 --steps 22 --verify',
                          'cover_search.py 5_4_22_1_a 4_4_22_1_a 6_4_22_1_a 7_4_22_1_a 8_4_22_1_a 9_4_22_1_a',
                          'compress_mellin.py 9 8 7 --steps 0 --fine 2 --blocks 7 --limits .05 800 .15 500 --tag b --verify',
                          'compress_mellin.py 7 12 --steps 0 --fine 2 --blocks 7 --limits .05 800 .15 500 --tag b --verify',
                          'compress_mellin.py 10 11 --steps 0 --fine 2 --blocks 7 --limits .05 800 .15 500 --tag b --verify',
                          'repair_fine.py repair'],
                  offline=rows,builds=times,audited_theorems=audit)
    result['optimization_history'] = [
        'First LP exchange stalled on already active rows. The second run restricts new rows to those outside the active set.',
        'The initial 7-width fine solve had no Yukawa block and the baseline repair routine rejected it. The rerun uses an explicit low-mass negative contact.',
        'Reference sign failures are retained. In the second cover a slower Yukawa rate is added only when needed. All modified candidates are rechecked.']
    if 'M1MellinShardActive' in times:
        active = times['M1MellinShardActive']
        result['direct_shard'] = dict(panel='theta=0.7, u=0.6718, dyadic lower endpoints, two adjacent radial leaves',
                                      widths=5,decays=5,blocks=4,groups=60,leaves=2,
                                      status='verified' if active['exit']==0 else 'failed',
                                      scope='Expression including contact terms, both piecewise-linear profiles and a binary cover. No interpolation proof or full-domain claim.',
                                      measured=active, center=point_residual())
        result['direct_shard']['replication_scenario'] = dict(
            basis='Independent copies of this complete two-leaf shard on two slots, including per-module startup and without queue delay. No scaling to interpolation nodes.',
            shards_15min=2*int(900/active['wall_s']), shards_45min=2*int(2700/active['wall_s']))
    if (here/'gaussian.json').exists():
        z = json.loads((here/'gaussian.json').read_text())
        from gaussian_fallback import objective
        c = objective(z)
        result['gaussian'] = dict(exact_C_upper=str(c),q=str(F(math.ceil(c*10**9),10**9)),widths=z['w'],
                                  rank=len(z['C']),knots=len(z['knots']),
                                  leaves=(lean/'M1MellinCertDataGaussian.lean').read_text().count('(.leaf '),
                                  checked=all(k in audit for k in ['M1MellinCertDataGaussian','M1MellinCertDataGaussianReal']))
    result['tier1'] = 'UNDECIDED'
    result['tier2'] = 'UNDECIDED'
    active_lean = [n for n in times if not n.endswith('.audit')]
    gaussian_modules = ['M1MellinCertDataGaussian','M1MellinCertDataGaussianReal','M1MellinCertified']
    dependencies = gaussian_modules
    if all(n in times for n in gaussian_modules):
        result['gaussian']['dilation'] = dict(scale='966433/1000000',
            C_upper='1141033081649/1000000000000',
            finite_rank='PerdewSunSchurPSD.m1_gaussian_fallback_all_density_ennreal',
            countable_trace='PerdewSunSchurPSD.m1_gaussian_fallback_countable_trace',
            audited=all(n in audit for n in gaussian_modules))
        result['all_new_modules_sum_s'] = round(sum(times[n]['wall_s'] for n in active_lean),2)
        result['gaussian']['dependency_time_sum_s'] = round(sum(times[n]['wall_s'] for n in dependencies),2)
        result['gaussian']['dependency_modules'] = dependencies
        result['gaussian']['timing_scope'] = ('Sum of actual successful compilations from this worktree, '
            'excluding queue waits, audits, prebuilt Stage 1/2 modules and WP-B1. Not a timed clean parallel build.')
    result['audit_total'] = sum(audit.values())
    result['search'] += ['cover_search.py --floor 50 12_7_0_2_b_repaired','repair_fine.py tight', 'repair_fine.py trim', 'cover_search.py --floor 50 10_7_0_2_b_trim',
                         'cover_search.py --floor 50 11_7_0_2_b_trim 12_7_0_2_b_trim']
    below = [x for x in rows if x['continuum'] and x['below_1_093741']]
    result['offline_record_candidates'] = [x.get('name',x.get('tag')) for x in below]
    replay = work/'replay'
    if (replay/'fallback.time').exists() and (replay/'fallback.time').stat().st_size:
        base = timing(replay/'fallback.time')
        modules = {n:timing(replay/(n+'.time')) for n in gaussian_modules
                   if (replay/(n+'.time')).exists() and (replay/(n+'.time')).stat().st_size}
        result['gaussian']['fresh_build'] = dict(
            command='bash attempts/Conjectures/W4_PerdewSunNewTools/stage3_track_b2_lean_cert/replay.sh fallback',
            scope='One queue slot, two Lean workers, fresh output directory. Includes lake env resolution. Excludes queue wait, prebuilt dependencies and subsequent audits.',
            overall=base, modules=modules,
            verified=base['exit']==0 and len(modules)==len(gaussian_modules) and
                all(m['exit']==0 for m in modules.values()))
    if below:
        result['strongest_offline'] = min((x for x in below if 'ref_ceiling' in x),key=lambda x:F(x['objective']), default={}).get('ref_ceiling')
        result['fewest_groups_below_threshold'] = min(x['groups'] for x in below)
        result['fewest_measured_polynomial_panels_below_threshold'] = min(x['accepted_panels'] for x in below)
        result['minimum_scope'] = 'Among measured candidates only. Neither group count nor number of panels is a proved minimum.'
    result['coverage_scope'] = ('The direct kernel panel theorem concerns the decoded dyadic Gram expression. '
        'The full Mellin Gram-to-factor identity, continuum interpolation and candidate-specific tail inequalities '
        'have not been checked in Lean. The Gaussian certificate has its own full continuum proof.')
    result['resource_scope'] = ('Each time entry measures the indicated process with GNU time -v. '
        'Full Mathlib builds during WP-B1 activity reserved both slots. '
        'Cross-job simultaneous RSS was not sampled continuously.')
    result['reason'] = ('The direct arithmetic shard does not certify whole interpolation panels. '
                        'No full pure-Lean cost for the interpolated cover was measured. '
                        'The 7-9 width search did not meet the record threshold.')
    (here/'TIER_COST_CURVE.json').write_text(json.dumps(result,indent=2)+'\n')
    raw = []
    if replay.is_dir():
        for p in sorted(replay.glob("*.time")):
            if p.stat().st_size:
                raw.append("replay/"+p.name)
                raw.extend(x.strip().replace(str(here.parents[3])+"/", "") for x in p.read_text().splitlines()
                           if any(k in x for k in ("Command being timed:", "Maximum resident set size", "Elapsed (wall", "Exit status:")))
    for path in sorted(work.glob('M1Mellin*.time')):
        if not path.stat().st_size: continue
        raw.append(path.name)
        raw.extend(x.strip().replace(str(here.parents[3])+'/', '') for x in path.read_text().splitlines()
                   if 'Command being timed:' in x or 'Maximum resident set size' in x
                   or 'Elapsed (wall' in x or 'Exit status:' in x)
        log = path.with_suffix('.log')
        if log.exists() and '.audit.' in log.name:
            raw.extend(x for x in log.read_text().splitlines() if x.startswith('[verify_axioms]') and
                       ('axioms=[' in x or 'PASS:' in x))
    (here/'B2_BUILD_LOG.txt').write_text('\n'.join(raw)+'\n')


if __name__=='__main__':
    report()
