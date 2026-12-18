"""Combine solver output, exact shell moments and archived objective."""
import json, re, sys
from pathlib import Path
from decimal import Decimal as D
from fractions import Fraction as F
import numpy as np, scipy
from exact_lower import decimal
def rd(n):return json.loads(Path(n+'.json').read_text())
def _sanitize_argv(cmd):
    return re.sub(r'^/\S*python(?:3(?:\.\d+)?)?\b', '$PYTHON', cmd)
def stats(n):
    p=Path(n+'.log')
    if not p.exists():
        return dict(log=str(p),status='not_present_in_clean_checkout')
    s=p.read_text()
    def field(pat):return re.search(pat,s).group(1)
    t=field(r'Elapsed .*?: ([\d:.]+)').split(':')
    return dict(log=str(p),argv=_sanitize_argv(field('Command being timed: "(.*?)"')),elapsed_s=sum(float(v)*60**i for i,v in enumerate(reversed(t))),
                peak_rss_KiB=int(field(r'Maximum resident set size .*?: (\d+)')),user_cpu_s=float(field(r'User time .*?: ([\d.]+)')),
                exit='SIGTERM' if 'terminated by signal 15' in s else int(field('Exit status: (\\d+)')))
a=rd('lower');row=a['rows'][-1];lo=D(row['E_lower'])
archive=Path('archived.log').read_text();up=F(re.search('exact upper objective (.*)',archive).group(1))
target=D('1.09243721447384342935235999601613735')
m1=rd('ex1_hold');m2=rd('ex2_hold');m3=rd('independent')
refit=rd('ex2_refit');strong=refit['D3_Jordan']['C']
p=np.load('ex2.npz')
jobs='witness lower archived sym1 sym2 fine cuts audit cuts_audit dual1 nt1 mixed1 pure1 ex1 ex2 hold1 hold2 independent support refit'.split()
runs={name:stats(name) for name in jobs}
if 'exit' in runs['sym2']:
    runs['sym2']['replay_extra_arg']='--polish'
if 'exit' in runs['cuts']:
    runs['cuts']['replay_note']='time capped, use 21 in place of 65 and remove the 162 second exit to reproduce the last saved iteration independent of speed'
_rss_vals=[j['peak_rss_KiB'] for j in runs.values() if 'peak_rss_KiB' in j]
out=dict(verdict='STILL_INCONCLUSIVE',status='partial',target_expression='1174/1000 * 3/4 * (6/pi)^(1/3)',target=str(target),
         primal_best_feasible_lower=float(lo),primal_best_feasible_lower_decimal=row['E_lower'],
         primal_feasibility=dict(**row,A_violation=0,M_violation=0,H_min_eigenvalue=None,H_spectral_infimum=0,
            H_strictly_positive_on_nonzero_vectors=True,uniform_positive_gap=False,
            symbol_lower='2e-22',global_proof='Finite positive marked pair squares plus w times the normalized Poisson law on theta=1. K_omega=c T_omega^*T_omega+2w exp(-k). Completing the constant contact costs at most M(0)<1. High-k unit vectors with zero contact send the form to zero. No zero eigenvector.',
            limiting_symbol='c |sum m_i sqrt(b_i) exp(i omega log b_i)|^2 + 2w. All real omega. The same squares cover k in [10,100] and both unbounded ends.',
            normalization='rho=sum a_i^3 1_i, S=int rho, b_i=a_i/S^(1/3), m_i=b_i^3 vol_i, J=sum b_i m_i, c=(1-slack)/J. Heat G_t on each shell. A=cJ+2w. Sum of smoothed shell indicators <=1 implies M<=cJ+2w/pi^2. Heat loss <=4 pi t int rho^2 before normalization. E_shell=c D(G_t*rho/S).',
            computation='exact_lower.py sums integer polynomial increments on each linear interpolation segment with forward differences. 8589934592 shells are implicit. Outward rational bounds. The exact source belongs to the marked-square subfamily with a positive diagonal. No general optimality claim.',parameters=a),
         dual_best_training=m2['cost'],dual_best_holdout_repaired=m3['three_grid_cost'],holdout_max_deficit=m2['holdout_worst']['positive_deficit'],
         dual_repair_scope='Three finite sampled grids only. The third grid found a residual after the first two repairs. The final increment covers it while preserving the earlier grids. No interval verification of new upper endpoint.',
         dual_holdout_details=[m1,m2,m3],dual_objective_minus_target=m3['three_grid_cost']-float(target),
         continuum_upper_rounded=1.093694517702,continuum_upper_exact_rational=str(up),
         continuum_evidence=dict(input='../stage3_track_b2_lean_cert/fine_12_13_trim.json',recomputed='archived.log',sweep='../stage3_track_b2_lean_cert/FINE_TRIM_LOG.txt',continuum_sweep_here='not_run'),
         bracket_width=float(up-F(lo)),bracket_width_decimal_upper=decimal(up-F(lo),24,True),
         sampled_separation_only=m3['three_grid_cost']-float(lo),target_minus_lower=str(target-lo),goal_width=0.0003,
         width_goal_met=False,side_of_target_known=False,
         formulation=dict(labels='theta in (0,1], dmu_theta=4 pi u^2 p_theta(u)du. A=sum theta^3(1+theta) mass, E=sum theta^3 int dmu/u, M(r)=sum [p_theta(r)+theta^4 p_theta(r/theta)].',
             homogeneous='x=log k, s=-log theta. K=forward + adjoint. Forward action sums theta^(7/2) phat_theta(exp x) psi(x+s). Mellin characters conjugate the homogeneous shifts. H adds contact 1 and cross K1 in unscaled radial Fourier coordinates. S(omega)=2 sum theta^(7/2) mass cos(omega s).',
             dual='Min alpha + contact + 4 pi int u h(u)du. Residual theta^3[1-alpha(1+theta)u] + 2 theta^2 u sum Re[theta^(i omega) int sinc(ku) (conj(v+psi(k))(v+psi(k/theta))-|v|^2) k^2 dk/(2 pi^2)] - h(u) - theta^6 h(theta u). Contact=sum |v|^2. Nonnegative mixture of complex rank-one rays for each Hermitian PSD block.',
             restriction='26 Gaussian widths, 4 Yukawa rates, whitened into 27 radial directions plus contact. Seven independently weighted archived blocks including Laguerre, cosine and Gaussian modulation. Finite pricing in the directed complex cone. A negative pricing eigenvalue remains, so no asymptotic floor follows.',omega=p['omega'].tolist(),training_rounds=int(p['iteration']),min_pricing_eigenvalue=float(p['min_pricing_eig']),
             primal_search='Lambda=theta^(7/2) mu in z=sqrt(theta)u. Reflected log-label cubic splines, Gaussian-smeared radial shells, diagonal atom, exponential stabilizer. Log-det barrier on 486 columns. Separate 824-column LP with contact and homogeneous eigenvector cuts including bands 10..100, discrete symbol and marginal inequalities. Nyström quadrature and regridding.'),
         primal_search=dict(barrier_rejected=rd('sym2_audit'),cutting_plane_rejected=rd('cuts_audit'),cuts_last_index=int(np.load('cuts.npz')['iteration']),
                 notes='Neither numerical primal is admissible. Contact and K are unweighted finite spectra, mid restricts K to 10..100, scaled and high are congruence-scaled. Symbol minimum after local refinement.'),
         binding_support_summary=dict(scope='LP shadow prices, not the unknown unrestricted extremizer. The positive-radius atoms cannot satisfy the continuous M cap without spreading.',fine=rd('ex2_support'),coarse=rd('ex1_support')),
         beyond_m1_recommendations=dict(physical_inequality='For normalized occupied vectors let p_ij=abs(g_ij)^2 and r=Re(g12 g23 g31). det>=0 gives p12+p13+p23<=1+2r. Jordan gives 2r<=(1+L)p23+1/(4L). Thus p12+p13<=1+L p23+1/(4L).',
             observed='On the fine price support, 15 of 483 inequalities fail even when the corresponding weaker vertex price passes. Equal windows [0.07091129234764856,0.10282137390409041], L=5/4: exact normalized score >1.45074, weaker score <0.87045. This excludes those prices only.',
             refit=refit,gain_fixed_columns=refit['baseline']['C']-strong,
             next='The observed change is too small to account for the target gap. Optimize smooth coupled triangle windows with the signed ring contraction integral Re(gamma_xy gamma_yz gamma_zx) dz=abs(gamma_xy)^2 for projections, retaining common spatial shell information. Check gain after refitting all spectral columns and dense holdout. For contractions the equality needs a projection reduction or slack.',
             unresolved='No violation established for a true M1 extremizer. The near-optimal feasible lower construction approaches a rank-one density source.'),
         discarded_attempts={'dual1,nt1,mixed1,pure1':'Exploratory real-block Newton solves were unstable, incomplete or failed Cholesky. Not bounds. Historical iterates and logs retained.','sym1,fine':'Slow or stalled barrier paths stopped by SIGTERM, excluded.','sym2':'Polished barrier path failed independent spectral refinement.'},
         reproduction=dict(directory='attempts/Conjectures/W4_PerdewSunNewTools/stage4_probe_m1_infimum',prefix='PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 taskset -c 0-4 /usr/bin/time -v',numpy=np.__version__,scipy=scipy.__version__,jobs=runs,
             cpu_only=True,largest_single_process_peak_RSS_KiB=max(_rss_vals) if _rss_vals else 0,sum_of_per_run_rss_KiB_conservative=sum(_rss_vals),
             replay_order='witness, lower, archived, sym2 with --polish, cuts, audit, cuts_audit, ex1, ex2, hold1, hold2, independent, support, refit. Run assemble.py for summary (missing historical pilot logs sym1/fine/dual1/nt1/mixed1/pure1 are recorded as not_present_in_clean_checkout).',
             helpers=['blas_limits.py','dual_nt.py','primal_symmetric.py'],timing='Per-run elapsed and peak RSS from GNU time, some runs overlapped. BLAS worker teams narrowed in small-matrix code.'),
         not_run=['continuum certification of new dual candidates','full infinite-dimensional optimum proof','Lean','GPU','Slurm'])
path=Path('PROBE_4B0_RESULT.json')
text=json.dumps(out,allow_nan=False,indent=2)+'\n'
if re.search(r'/(?:home|mnt|Users)/',text):
    raise RuntimeError('residual personal path detected in serialized output')
path.write_text(text)
print(path,len(path.read_bytes()),out['verdict'],out['bracket_width_decimal_upper'],out['dual_best_holdout_repaired'],out['beyond_m1_recommendations']['gain_fixed_columns'])
