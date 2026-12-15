"""Bundle numerical records. All input paths relative to probe directory."""
import json
from pathlib import Path
import numpy as np,scipy,clarabel,highspy,numba
def load(name):return json.loads(Path(name+'.json').read_text())
s4=load('../stage4_track_4b1_m1_infimum/summary')
lower=load('lower')
target=1.0924372144738432
pr={}
for name in ['coarse','fine','coupled']:
    train=load(name);a=load(name+'_audit');f=load(name+'_continuous')
    worst=min(f['omega'],key=lambda s:s['H_min'])
    pr[name]=dict(solver=train,grid_feasible=a['sanitized'],adversarial_clean=a['clean'],adversarial_raw=a['raw'],raw_training_spectrum=a['training_raw'],frequency_sweep=f['omega'],worst_contact=worst,piecewise_constant=f['piecewise_constant'],full_spectrum='rejected')
best=max(pr,key=lambda n:pr[n]['grid_feasible']['energy'])
p=pr[best];w=p['worst_contact']
primal=dict(method='Clarabel direct PSD, free nonnegative shell masses on a reflected cubic log-label spline dictionary plus the diagonal atom and a positive tail. No rank or Gram restriction on shell weights.',
    normalization='Lambda=theta^(7/2) dmu, z=sqrt(theta) u. A<=1, M(r)<=1, diagonal>=0, Mellin symbol>=0 on sampled grids. K PSD on the entire log-k mesh.',
    schur='D_omega=diag(k^(i omega)), K_omega=D_omega K D_omega*, B_omega=K_omega m, m_i=k_i^(3/2) sqrt(step/(2 pi^2)). Sum over bands of abs(m* K_band m) <= 1 suffices for the contact block at all omega on the finite mesh. This last inequality can overconstrain a finite truncation.',
    conditioning='Clip negative masses, add the smallest estimated diagonal stabilizer plus 1e-11 and rescale by the maximum sampled cap and absolute band sum, with 2e-12 margin.',
    audit='Offset log grids at h/2, h/4, h/7. Each sweep uses 321 omega in [0,20] plus 401 in [0,pi/step]. Eigenvalues are unscaled unless marked scaled. Step-function K Rayleigh integrals use the h/4 mesh eigenvectors with per-cell Gauss-Legendre orders 4 and 8. Numerical quadrature only.',
    dictionaries={'coarse':[.135,20,.070,.065],'fine':[.108,24,.056,.050],'coupled':[.155,17,.072,.067]},dictionary_fields=['h','spline_groups','radius_spacing','relative_width'],
    best_grid=best,best_raw_value=p['solver']['energy'],best_grid_value=p['grid_feasible']['energy'],worst_raw_H=min(s['H'] for s in p['adversarial_raw']['spectra']),worst_H=w['H_min'],worst_K=min(s['K_min'] for s in p['frequency_sweep']),new_full_spectrum_feasible=False,
    verified_lower=dict(source='../stage4_track_4b1_m1_infimum/primal.py',recomputed='gram(), table(cfg,[131072]), evaluate(data,131072,R)',same_exact_fraction=lower['E_lower_exact']==s4['lower_exact'],proof='K=c T* T + 2w exp(-k), B=K1, BB* <= M(0) K <= K. All characters. Rational cap and energy replay.',**lower),runs=pr)
cases={};choices=[]
for name in ('dual','continued','projected','polished'):
    rec=load(name+'_holdout')
    if name!='projected':
        history=load('history' if name=='dual' else name+'_history')
        rec['pricing']=[q for q in history if q['round']%40==0 or q==history[-1]]
    else:rec['projection']=load('projected')
    if max(rec[x]['positive_max'] for x in ['holdout_repaired','secondary_repaired','repair_post'])==0:
        choices.append((rec['repaired_objective'],name,'lift'))
    if Path(name+'_refined.json').exists():
        r=load(name+'_refined');rec['refinement']=r
        if max(r[x]['post']['positive_max'] for x in ['holdout','secondary'])==0:
            choices.append((r['repaired_objective'],name,'refined'))
    cases[name]=rec
value,name,method=min(choices)
min_raw=min(r['objective'] for r in cases.values())
dual=dict(training=[189,431],knots=216,omega=list(np.arange(0.,20.01,.25)),omega_count=81,stage4_nodes=len(s4['dual']['extended']['finite_pricing']['omega']),
    dictionary='7 fixed Gram columns reweighted. 12 Gaussian scales with Laguerre orders 0..4 (61 raw, 31 whitened including contact), separate Hermitian Yukawa block on 13 rates (14 with contact). Stage 4 active order-2 rays retained in dimension 26. Ray count order is old E, E4, Y. Pricing eigenvalue order is E4, Y.',
    branch='dual starts from Stage 4 extended pricing round 150. continued restarts from dual round 160. projected starts from dual round 110, adds 21 real 3x3 PSD blocks on complex directions. polished restarts from the projected PSD positive parts. Branch lengths are not additive.',
    solver='highspy simplex with persistent basis, 10 E and 3 Y directions per round at most. Clarabel subspaces contain an active ray, a preconditioned price gradient and a minimum eigenvector. Refit rows and columns after restoring the positive parts.',
    holdout='Numba scalar unwhitened kernel. Repair on 1407 x 1721 via segment lifts, alpha +4e-6 and a 2e-16 floor through 512 tapering to zero at 1024. Offset fractions (j+0.3827)/5 and (j+0.7219)/6 on separate angle grids with endpoint and tail probes. Refined hats use independent offsets 0.5217 and 0.22813.',
    failures=['Initial continuation stopped after the saved round 160 when an active scaled residual reached 1.6464340585331527e-7. Restarted from the saved factors.','Projected row exchange first subproblem objective 1.0807954353718296 had a full training residual 2.928922333946345. Excluded.','Pilot at round 155 had a positive tail residual 5.130525588863655e-25 at u=96.91 before extending the hats.'],
    best_training_value=min_raw,training_gap=min_raw-target,best_repaired_objective=value,repaired_gap=value-target,best_case=name,best_repair=method,below_target=False,pricing_converged=False,plateau_established=False,continuous_certification='not_run',runs=cases)
result=dict(probe='5A-0',status='partial',verdict='UNDECIDED',side_of_target_known=False,target=target,target_expression=s4['target_expression'],target_interval=s4['target_interval'],certified_bracket=[s4['lower'],s4['upper']],upper_source='../stage4_track_4b1_m1_infimum/summary.json',primal=primal,dual=dual,
    recommendation='Dual+Primal Squeeze',
    track_5A=dict(dual='Alternate HiGHS pricing and Clarabel updates on active Hermitian subspaces. Enrich near negative eigenmodes and refine small-u hats. Enforce a uniform sign for the slowest Yukawa contact at small theta, then certify the mixed-frequency tail and compact panels by interval arithmetic.',
    primal='Use the full log-k Schur block with adaptive phase and cutoff refinement. Feed the compact-support negative directions back as linear inequalities. Certify the diagonal, M on all radii, and the off-diagonal operator remainder including both tails before claiming a lower bound.',
    decision='Change direction only on a continuous dual upper bound below the target or a full-spectrum primal lower bound above it. Neither occurred.'),
    environment=dict(numpy=np.__version__,scipy=scipy.__version__,numba=numba.__version__,clarabel=clarabel.__version__,highspy=highspy.Highs().version(),cpu_only=True,OMP_NUM_THREADS=2,OPENBLAS_NUM_THREADS=2,MKL_NUM_THREADS=2,PYTHONDONTWRITEBYTECODE=1),
    not_run=['unrestricted M1 optimum','interval certification of new dual','continuum proof for new shells','Lean','GPU','Slurm'])
Path('PROBE_5A0_RESULT.json').write_text(json.dumps(result,allow_nan=False,indent=2)+'\n')
print(best,p['grid_feasible']['energy'],w['H_min'],name,method,min_raw,value,flush=True)
a=cases['polished'];q=cases[name];f=q.get('refinement')
lines=['# Probe 5A-0 · M1','', '~~~ini','verdict = UNDECIDED','C_PS = 1.0924372144738432','verified_interval = ['+', '.join(result['certified_bracket'])+']','lower_exact_replay = '+str(primal['verified_lower']['same_exact_fraction']),'','[Clarabel primal | sampled caps, all log-k bands, absolute contact-band bound]','grid = 408 r, 937 diagonal k, 521 symbol omega','audit = 3295 r, 6548 diagonal k, 40001 symbol omega, 721 contact omega per shifted grid','columns = shells, train k, raw E, finite feasible E, worst audit H, min audit K, max audit M']
for key,r in pr.items():
    lines.append(key+' = '+', '.join(map(str,[r['solver']['n'],r['solver']['grid']['coupled_k'],r['solver']['energy'],r['grid_feasible']['energy'],r['worst_contact']['H_min'],min(v['K_min'] for v in r['frequency_sweep']),r['adversarial_clean']['M']])))
lines+=['best_grid_K_Rayleigh_mid_high = '+str([p['piecewise_constant'][j]['order_8']['total'] for j in ['mid','high']]),'new_full_spectrum_feasible = false','','[HiGHS + Clarabel | 189 x 431, E4 dimension 31, Y dimension 14, omega 0:0.25:20]','pricing = 160 + 37 rounds from Stage 4','projection = round 110, 21 PSD blocks of size 3, 17 row exchanges, 28 HiGHS pricing rounds','columns = training C, training deficit, offset deficit 883x1097, repaired C, repaired deficit 883x1097, repaired deficit 857x1360']
for key,r in cases.items():
    lines.append(key+' = '+', '.join(map(str,[r['objective'],r['training']['positive_max'],r['holdout_raw']['positive_max'],r['repaired_objective'],r['holdout_repaired']['positive_max'],r['secondary_repaired']['positive_max']])))
lines+=['min_pricing_eig_E4_Y_polished = '+str(a['pricing'][-1]['min_eig']),'best_repair = '+name+' / '+method,'best_repaired_C = '+str(value),'gap_to_C_PS = '+str(value-target)]
if method=='refined':lines+=['refined_knots = '+str(f['knots']),'refined_deficits_883x1135_857x1183 = '+str([f[j]['post']['positive_max'] for j in ['holdout','secondary']])]
lines+=['pricing_converged = false','new_continuum_certificate = not_run','','[Track 5A]','architecture = Dual+Primal Squeeze','dual = HiGHS pricing + active Hermitian subspace SDP + hat refinement + uniform Yukawa tail sign + interval panels','primal = adaptive log-k phases and cutoffs + compact Rayleigh cuts + continuum marginal and operator bounds','decision = certified upper < C_PS or full-spectrum lower > C_PS','~~~','']
Path('NOTES.md').write_text('\n'.join(lines))
