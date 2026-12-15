"""Assemble the probe's machine-readable observations from completed jobs."""
from pathlib import Path
import json
import sys
import time
import numpy as np
from candidate import PUSH,LO,strict,write_json,protocol,threshold

WORK = Path('.work')
STAGE5 = PUSH/'.work/continued'


def describe(name):
    rows = strict(WORK/name/'pricing.log')
    best = min(rows,key=lambda r:r['C'])
    modes = dict(wide=(2,'full','stage5'),fast=(3,'fast','wide'),blend=(3,'lazy','stage5'))
    d,mode,source = modes[name]
    return dict(real_psd_block_size=d,mode=mode,resume=source,first=rows[0]['step'],last=rows[-1]['step'],seconds=rows[-1]['seconds'],
                best_step=best['step'],best_C_train=best['C'],max_scaled_at_best=best['max_scaled'],
                gap_at_best=best['gap'],error_at_best=best['err'],min_eig_at_best=best['min_eig'],
                first_below_0867=next((r['step'] for r in rows if r['C']<LO),None),
                first_below_train_goal=next((r['step'] for r in rows if r['C']<1.09233),None),
                C_by_step=[[r['step'],r['C']] for r in rows])


def result(folder,start):
    comparison = strict(folder/'comparison.json')
    trace = strict(folder/'quantized.search.json')
    spec = strict(folder/'quantized.json')
    _,q,tail = protocol(spec)
    if str(q)!=comparison['upper_exact'] or str(q)!=trace['upper_exact']:
        raise ArithmeticError('exact cost mismatch')
    info = strict(WORK/'primal.json')
    lower = info['shell']['refined']['E_lower']
    seed = strict(STAGE5/'pricing.log')[-1]
    prior = protocol(strict(PUSH/'record_cert.json'))[1]
    trajectories = {name:describe(name) for name in ('wide','fast','blend')}
    name = min(trajectories,key=lambda n:trajectories[n]['best_C_train'])
    best = trajectories[name]
    cov = {}
    for mode in ('standard','conservative'):
        file = folder/(mode+'.json')
        if not file.exists():
            cov[mode] = dict(status='not_run')
            continue
        report = strict(file)
        if report['upper_exact']!=str(q):
            raise ArithmeticError('cover mismatch')
        c = report['cover']
        cov[mode] = dict(status='passed',leaf_count=c['leaf_count'],seconds=report['seconds'],
                         cover=c['cover'],remainder=c['remainder'],small_theta=c['small_theta'],
                         normalized_direct_tail=c['normalized_direct_tail'],gram=report['gram'])
    covered = any(r['status']=='passed' for r in cov.values())
    with np.load(folder/'priced.npz') as z:
        dims = [z['W'+s].shape[1] for s in '0123']
        omega = z['omega']
    holds = trace['offset_holdouts']
    trials = []
    for file in sorted(WORK.glob('q*/comparison.json')):
        point = strict(file)
        log = strict(file.with_name('quantized.search.json'))
        replay = file.with_name('standard.json')
        trials.append(dict(step=point['step'],C_train=point['C_train'],
                           upper_exact=point['upper_exact'],quantized_C_candidate=point['quantized_C_candidate'],
                           margin_below_C_0867=point['margin_below_C_0867'],cube_sign_0867=point['cube_sign_0867'],
                           upper_minus_train=log['upper_minus_train'],holdout_max_deficit=point['holdout_max_deficit'],
                           holdout_max_signed=max(v['maximum'] for v in log['offset_holdouts']),
                           holdout_offsets=[r['offset'] for r in log['offset_holdouts']],
                           candidate_file='candidate.json' if file.parent==folder else str(file.with_name('quantized.json')),
                           standard_cover='passed' if replay.is_file() else 'not_run',
                           leaves=strict(replay)['cover']['leaf_count'] if replay.is_file() else None))
    holdout_pass = [x for x in trials if x['holdout_max_deficit']==0.]
    strongest = min(holdout_pass,key=lambda x:x['quantized_C_candidate'])
    if strongest['standard_cover']=='not_run' and strongest['quantized_C_candidate']<float(q):
        raw = strict(strongest['candidate_file'])
        if str(protocol(raw)[1])!=strongest['upper_exact']:
            raise ArithmeticError('additional candidate cost')
        strongest['candidate_file'] = 'candidate_unverified.json'
        Path(strongest['candidate_file']).write_text(json.dumps(raw,allow_nan=False,separators=(',',':'))+'\n')
    audits = strict(folder/'audit.json') if (folder/'audit.json').is_file() else None
    out = dict(**threshold(q),best_C_train=best['best_C_train'],best_train_step=best['best_step'],
               best_train_checkpoint=f'.work/{name}/priced.npz',
               best_train_run=name,best_train_minus_primal=best['best_C_train']-float(lower),
               best_train_margin_below_C_0867=float(LO)-best['best_C_train'],
               candidate_step=comparison['step'],candidate_source=comparison['source'],
               candidate_C_train=comparison['C_train'],refined_before_lift=trace['refined_before_lift'],
               upper_minus_candidate_train=trace['upper_minus_train'],
               holdout_max_deficit=comparison['holdout_max_deficit'],holdout_max_signed=max(h['maximum'] for h in holds),
               holdout_points=sum(a['shape'][0]*a['shape'][1] for a in holds),offset_holdouts=holds,
               best_primal_lower_bound=float(lower),best_primal_lower_decimal=lower,
               best_primal_lower_exact=info['shell']['refined']['E_lower_exact'],
               primal_above_C1_established=False,primal=info,
               stage5=dict(checkpoint_step=seed['step'],C_train=seed['C'],upper_exact=str(prior),
                           C_cert=float(prior),cert_minus_threshold=float(prior-LO)),
               basis_config=dict(blocks=['E2','E4','Y','E6'],dimensions=dims,laguerre_max=6,
                  pair_degree_max=12,omega_min=float(omega[0]),omega_max=float(omega[-1]),
                  omega_step=float(omega[1]-omega[0]),search_frequencies=len(omega),
                  rates_p=spec['p'],rates_y=spec['y'],slowest_contact=str(tail),
                  trained_grid=trace['grid'],refined_grid=trace['refined_grid'],
                  export_frequency_cap=30,removed_above_30=comparison['removed_above_30'],
                  candidate_blocks=len(spec['blocks']),candidate_rank_one_rows=sum(len(b['factors']) for b in spec['blocks'])),
               pricing_trajectory_summary=trajectories,restricted_support_lp=strict(WORK/'screen.json'),
               continuum_cover=cov,continuum_verified=covered,certificate_input='candidate.json',
               quantized_trials=trials,best_quantized_holdout=strongest,
               independent_audits=audits,arb_marginal_audit=(strict(folder/'marginal.json') if (folder/'marginal.json').is_file() else 'not_run'),
               lower_bound_method='heat-smoothed vector-valued shell Gram',
               certified_upper_ceiling_12dp=f'{-((-q*10**12)//1)/1e12:.12f}' if covered else None,
               optimality_proved=False,lean='not_run',
               recommended_track_6a_recipe=dict(
                  resume='../stage5_track_5a_push/.work/continued/priced.npz',
                  search='price.py',checkpoint_step=comparison['step'],mode='lazy',real_psd_block_size=3,solver='Nesterov-Todd',
                  svd_weight_floor_E=2e-6,svd_weight_floor_Y=1e-6,
                  search_grid_omega=[0,48,.125],export_max_omega=30,
                  next_continuum_replay=strongest['candidate_file'],
                  refine='../stage5_track_5a_push/refine.py',refit_after_frequency_removal=True,
                  dyadic_bits=dict(knots=35,h=48,alpha=47,contact=39),
                  threshold_formula='1000^3 * upper_exact^3 < 2 * 867^3',
                  verifier='../stage5_track_5a_push/verify_m1_laguerre.cpp',verification_modes=['conservative','standard'],
                  retain_E6=True,expand_rates=False,primal_sdp_as_certificate=False,
                  thread_environment=dict(OMP_NUM_THREADS=2,OPENBLAS_NUM_THREADS=2,MKL_NUM_THREADS=2,
                                          PYTHONDONTWRITEBYTECODE=1,TMPDIR='.work'),
                  commands=['mkdir -p .work/reprice',
                            f"python -B price.py {comparison['step']} ../stage5_track_5a_push/.work/continued .work/reprice 3 lazy",
                            f"python -B candidate.py fit selected reprice {comparison['step']}",
                            'g++ -O3 -std=c++17 -frounding-math -fno-fast-math -ffp-contract=off -pthread ../stage5_track_5a_push/verify_m1_laguerre.cpp -o .work/verify_m1_laguerre',
                            'python -B candidate.py standard replay candidate.json',
                            'python -B candidate.py conservative replay candidate.json',
                            f"python -B candidate.py standard strongest {strongest['candidate_file']}"]),
               runtime=dict(threads_per_job=2,device='CPU',GPU='not_run',Slurm='not_run'),
               wall_scope='inspection, pricing, primal, refinement, holdouts and verification including overlapping jobs',
               wall_seconds=round(time.time()-start,3))
    Path('candidate.json').write_text(json.dumps(spec,allow_nan=False,separators=(',',':'))+'\n')
    write_json('PROBE_6A0_RESULT.json',out)
    print({key:out[key] for key in ('best_C_train','candidate_C_train','quantized_C_candidate',
          'cube_sign_0867','margin_below_C_0867','holdout_max_deficit','continuum_verified','wall_seconds')})


if __name__=='__main__':
    result(WORK/sys.argv[1],float(sys.argv[2]))
