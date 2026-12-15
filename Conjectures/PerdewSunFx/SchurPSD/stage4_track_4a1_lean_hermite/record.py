"""Summarize the bounded milestone runs. No absolute paths or raw logs in JSON."""
import json
import re
from fractions import Fraction as F
from cover import HOME, NAME, Q, up

WORK=HOME/'.work'
GOALS=['1.09985','1.105','1.115']
BASELINE={'C':'1141033081649/1000000000000','C_decimal':'1.141033081649',
          'source':'lean/PerdewSunSchurPSD/M1MellinCertified.lean',
          'theorems':['PerdewSunSchurPSD.m1_gaussian_fallback_all_density_ennreal',
                      'PerdewSunSchurPSD.m1_gaussian_fallback_countable_trace'],
          'stage4_rebuild':'not_run'}

def strict(pairs):
    d={}
    for k,v in pairs:
        if k in d:
            raise ValueError('duplicate key '+k)
        d[k]=v
    return d

def reject(x):
    raise ValueError('nonfinite number '+x)

def read(path):
    return json.loads(path.read_text(),object_pairs_hook=strict,parse_constant=reject)

def save(path,d):
    s=json.dumps(d,allow_nan=False,ensure_ascii=False,indent=2)+'\n'
    if re.search(r'/(?:home|mnt/nvme01)/',s):
        raise ValueError('non-relative path')
    path.write_text(s)
    if d!=read(path):
        raise ValueError('round trip mismatch')

def ceil12(x):
    n=up(x.numerator*10**12,x.denominator)
    return f'{n//10**12}.{n%10**12:012d}'

def timing(name):
    path=WORK/(name+'.time')
    log=WORK/(name+'.log')
    if not path.is_file() or not path.stat().st_size:
        if log.is_file() and log.stat().st_size:
            raw=log.read_text()
            return {"status":"running","no_axioms":re.findall(r"'([^']+)' does not depend on any axioms",raw)}
        return {'status':'not_run'}
    data=path.read_text()
    def find(pattern):
        return re.search(pattern,data).group(1)
    elapsed=find(r'Elapsed .*: ([.\d:]+)')
    parts=elapsed.split(':')
    wall=round(sum(float(t)*60**i for i,t in enumerate(reversed(parts))),2)
    rc=int(find(r'Exit status: (\d+)'))
    sig=re.search(r'Command terminated by signal (\d+)',data)
    if sig:
        rc=128+int(sig.group(1))
    item=dict(status='passed' if rc==0 else 'timeout' if rc==124 else 'failed',
              exit=rc,elapsed_s=wall,user_s=float(find(r'User time \(seconds\): (\S+)')),
              system_s=float(find(r'System time \(seconds\): (\S+)')),
              peak_rss_KiB=int(find(r'Maximum resident set size \(kbytes\): (\d+)')))
    if log.exists():
        raw=log.read_text()
        if '[build_queue]' in raw:
            item['diagnostic_errors']=raw.count('error:')
            item['no_axioms']=re.findall(r"'([^']+)' does not depend on any axioms",raw)
            groups=re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",raw)
            item['standard_axioms']=[t for t,a in groups if a=='propext, Classical.choice, Quot.sound']
            item['other_dependencies']={t:a for t,a in groups if a!='propext, Classical.choice, Quot.sound'}
    return item

def main():
    primary_run=max(('cleanTaylor','analysis-1.09985'),
                    key=lambda k: (WORK/(k+'.time')).stat().st_mtime if (WORK/(k+'.time')).exists() else 0)
    analytic=timing(primary_run)
    if analytic['status']=='passed':
        analytic['theorem_count']=len(analytic['standard_axioms'])+len(analytic['no_axioms'])
    data=[]
    for goal in GOALS:
        case=read(WORK/goal/'counted.json')
        case['cost_ceiling_12']=ceil12(F(case['cost']))
        case['offline']='passed'
        case['common']=timing('common-'+goal)
        case['heaviest_shard']=timing('shard-'+goal)
        case['analytic']=analytic if goal=='1.09985' else timing('analysis-'+goal)
        case['generator']=timing(goal)
        sh=case['heaviest_shard']
        sh['completed_panel_decisions']=len(sh.get('no_axioms',[]))
        if sh['status']=='timeout' and not sh['other_dependencies'] and not sh['diagnostic_errors']:
            sh['gate']='failed'
            sh['gate_reason']='The bounded compilation timed out before completing the heaviest section.'
        elif sh['status']=='passed':
            raise RuntimeError('A complete shard now requires a new gate decision')
        else:
            sh['gate']='unknown'
        data.append(case)
    complete=all(c['heaviest_shard']['gate']=='failed' for c in data)
    status='FALLBACK_RETAINED' if complete else 'PARTIAL'
    earlier={
        'probeCommon':'First arithmetic prototype',
        'probeShard':'Two-panel probe. Rejected because of propext.',
        'taylor1':'Dependency root shadowed a cached module. Added relative symlinks in scratch.',
        'taylor2':'Derivative elaboration and normalization errors',
        'commonMain':'Structural hat recursion before top-level matcher repair',
        'mainShard':'First full 1.09985 section, before top-level matcher repair',
        'taylor3':'Profile, tail and contact proof errors',
        'taylor4':'Contact sum normal form error',
        'taylor5':'Cost and abstract mixed derivative inequalities',
        'common105':'Intermediate arithmetic before top-level matcher repair',
        'shard105':'Stopped after the first declaration exposed propext through the nested matcher.',
        'checkOnly':'Replaced the nested list matcher with explicit arity checks and structural projection.',
        'taylor6':'Term derivative namespace and reduction errors',
        'taylor7':'Monomial derivative recurrences and mixed derivative commutation',
        'taylor8':'Direct sign and Gram expansion. Corrected a deprecated inequality lemma.',
        'wrapper':'The Lean subprocess passed. The first wrapper failed in postprocessing when the audit option was added during compilation. Rebuilt in a fresh invocation.',
        'taylor9':'Contact sum normalization, Laguerre envelope, and knot endpoint proof corrections.',
        'taylor10':'Preserve exp(-z) <= 1 in the monomial envelope and remove unreachable tactics.',
        'old_main':'Full section before pulling the common radial factor outside the interval sum.',
        'old_105':'The third panel was rejected. The Lean implementation multiplied by u before summing the Gaussian groups. Corrected the order to match the offline checker.',
        'inspect':'Diagnostic evaluation of the rejected 1.105 panel. The old cubic contribution raised the constant by 0.004121766343966284.',
        'inspectRepaired':'Diagnostic only. The ten derivative boxes and six polynomial coefficients then matched the offline integers exactly.'}
    for p in WORK.glob('taylor[0-9]*.time'):
        earlier.setdefault(p.stem,'Expanded real proof development')
    archive=[]
    for key,reason in sorted(earlier.items()):
        time=timing(key)
        if time['status'] in ('not_run','running'):
            continue
        for k in ['standard_axioms','no_axioms','other_dependencies']:
            if k in time:
                time[k]=len(time[k])
        archive.append(dict(run=key,description=reason,measurement=time))
    audit=timing('audit')
    if audit.get('status')=='passed':
        recorded=set(audit['standard_axioms']+audit['no_axioms'])
        expected=set(analytic['standard_axioms']+analytic['no_axioms']+BASELINE['theorems']+
                     ['PerdewSunSchurPSD.HermiteData.check'])
        if recorded!=expected or audit['other_dependencies'] or analytic['other_dependencies']:
            raise ValueError('unresolved theorem inventory or unexpected dependency')
        if not all(name in audit['standard_axioms'] for name in BASELINE['theorems']):
            raise ValueError('baseline declaration audit')
    curve=dict(package='WP-4A-1',status=status,witness=NAME,base_commit='a21378d8',
               offline_method='Homogeneous w,1-w basis with w=B*t^2/(A+B*t^2). Exact positive-denominator arithmetic. Degree two at the midpoint, interval supremum of every third partial, nine Bernstein ordinates on each accepted subrectangle. Endpoint and intervening knot minima for both profile arguments.',
               fallback_method='Keep all Gram factors, widths and alpha. For the two relaxed rungs add 99% of the available cost gap to a piecewise linear buffer with samples 1/(1+32*u^4) below 8 and zero beyond, rounded down on the fixed point lattice.',
               analytic_source='taylor.lean.in plus the rational witness emitted by candidate.py',
               analytic_obligations=['homogeneous mixed partial recurrences and total-degree two Taylor remainder',
                                     'nine tensor Bernstein controls and midpoint coefficient rounding error',
                                     'both endpoints and all interior knots for both profile arguments',
                                     'exact cost and moment, explicit unscaled direct tail sign at u>=64',
                                     'full corner 0<theta<=2^-32 and the conditional witness_reduced conversion'],
               unit_denominator=str(Q),pi_cost_upper='6283185307179586477/2000000000000000000',
               exp='For x<128, n=2^68, y=x/n: round (1-y)^n down and (1-y+y^2)^n up by 68 squarings. Use the joint monotone bound for x>=128.',
               verification='measure.py recounts unique arguments and checks the signed rectangle boundary against the full outer box. All proof timings are GNU time -v inside the queue excluding queue wait.',
               cpu={'python':'5-7','lean':'10-11','gpu':0},
               compilation='taskset -c 10-11 env CRNT_BUILD_SLOTS=8 CRNT_LAKE_JOBS=1 CRNT_LEAN_THREADS=2 ./scripts/build_queue.sh /usr/bin/time -v timeout 299s stdbuf -oL -eL lean -DwarningAsError=true -R <scratch-src> -o <scratch-output> <module>',
               toolchain='leanprover/lean4:v4.34.1',
               limits={'shards':12,'shard_s':300,'analysis_s':300,'shard_KiB':3670016,
                       'analysis_KiB':9437184,'projected_two_slots_s':2400,'timeout_s':299},
               partition='Contiguous panel cuts at multiples of 1/12 total weight. Weight 100 per Taylor panel plus one per polynomial subleaf, 12 per direct interval. Only the highest-weight section is emitted, one theorem per panel.',
               projected_two_slots_s=None,projection_status='No complete timed shard available',
               offline_recount=timing('geometry') if (WORK/'geometry.time').exists() else timing('measure'),runs=data,development=archive,
               cached_import_audit=audit,baseline=BASELINE,formal_fanout='not_run',final_assembly='not_run')
    summary=dict(package='WP-4A-1',status=status,witness=NAME,record=BASELINE,
                 new_record=None,offline=[dict(goal=d['goal'],cost=d['cost'],ceiling=d['cost_ceiling_12'],
                     panels=d['stats']['panels'],taylor=d['stats']['taylor'],direct=d['stats']['direct'],
                     subleaves=d['stats']['subleaves'],unique_exp=d['stats']['unique_exp_arguments'],
                     tail_slabs=d['stats']['tail_slabs'],heaviest=d['shards'][0],
                     shard_status=d['heaviest_shard']['status'],
                     completed_panel_decisions=d['heaviest_shard']['completed_panel_decisions'],
                     elapsed_s=d['heaviest_shard'].get('elapsed_s'),
                     peak_rss_KiB=d['heaviest_shard'].get('peak_rss_KiB')) for d in data],
                 primary_analysis=analytic,common_checker='PerdewSunSchurPSD.HermiteData.check',
                 analytic_core='PerdewSunSchurPSD.HermiteTaylor.witness_reduced',
                 cost_theorem='PerdewSunSchurPSD.HermiteTaylor.budget_ok',
                 cached_import_audit=audit['status'],
                 fallback_analysis={r['goal']:r['analytic']['status'] for r in data[1:]},
                 complete_data_shards=0,official_modules_added=[],
                 remaining_radial_domains=['delta <= theta <= 1, 0 < u <= 64',
                                           'delta <= theta <= 1, u >= 64'],
                 delta='1/4294967296',
                 numerical_gate='partial',lean_numerical_certificate=False,resource_gate='failed' if complete else 'unknown',
                 lean_scope='Scratch arithmetic only. A successful decision certifies the indicated panel predicate on generated constants. The conditional witness_reduced proves the small-scale corner, including arbitrarily large u. The interval checker, grouped coefficient table, compact cover and remaining scaled tail slabs still need formal verification.',
                 final_theorems={'m1_hermite_all_density_ennreal':'not_run','m1_hermite_countable_trace':'not_run'},
                 final_build='not_run',global_axiom_audit='not_run',
                 costs='STAGE4_COST_CURVE.json')
    save(HOME/'STAGE4_COST_CURVE.json',curve)
    save(HOME/'summary.json',summary)
    print(status,[(r['goal'],r['shard_status'],r['completed_panel_decisions']) for r in summary['offline']])

if __name__=='__main__':
    main()
