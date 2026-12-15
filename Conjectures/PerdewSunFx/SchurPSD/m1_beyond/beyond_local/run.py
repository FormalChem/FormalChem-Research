"""Reproduce BEYOND_LOCAL_FINDINGS.txt from the original two NPZ archives, on CPU."""
import os
import sys
if not sys.dont_write_bytecode:
    raise SystemExit("Use python3 -B run.py")
if hasattr(os,'sched_getaffinity'):
    os.sched_setaffinity(0,sorted(os.sched_getaffinity(0))[:2])
for name in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS'):
    os.environ[name]='1'

import numpy as np
import scipy
from continuum import (TARGET,calibration,product_majorant,haar,pentagon,three_balls,
                       cloud,benchmark_cut,small_radius)
from projection import replica_check
from level_windows import (price_bank,discrete_pairs,continuous_pairs,sinc_floor,
                           sign_price,radial_mark_price)
from triangles import search,BinnedPairs,triangle_ray,optimize_continuous
from triangle_extension import atomic_ordered,extension,DualCut
from verify_cut import exact_witness_price
from refit import archived_geometric_mean,full_refit,grid_arrays
from joint import joint_runs


def emit(label,*numbers):
    print(label,' '.join(f'{v:.12g}' for v in numbers),flush=True)


def core():
    print('W4 single-spin exchange | beyond_local | reproducible numerical and algebraic checks')
    print('run from this directory with PYTHONDONTWRITEBYTECODE=1 '
          'python3 -B run.py')
    print('sources: Perdew-Sun, Eq. (19), https://arxiv.org/pdf/2206.09974 ; '
          'Lewin-Lieb-Seiringer, Eq. (13), https://arxiv.org/pdf/2203.12473')
    print('scope: arbitrary nonuniform contractions in R^3. X=-E_x, I=integral rho^(4/3), '
          'a=rho^(1/3), theta=min(a,b)/max(a,b), u=max(a,b)*r.')
    print('inputs: ../mellin_mod_converged.npz (atomic grid), ../primal_mod.npz (piecewise continuum model).')
    print('numpy',np.__version__,'scipy',scipy.__version__)
    ueg,c1,r,m=calibration()
    emit('target, UEG momentum-ball integral, rank-one Lane-Emden, first zero, dimensionless mass:',TARGET,ueg,c1,r,m)
    print('Lane-Emden rounds to 1.0918172 at seven decimals. The underlying ODE value is slightly smaller.')
    print('\n[Nonadditive majorants | continuum.py and level_windows.py]')
    alpha,cm,cap,floor,r0,r1=product_majorant()
    print('M=(exp(2)/6r)*a^3*b^3*exp(-3*alpha*r*(a+b)); X<=alpha*I+integral M. '
          'Spherical averaging is an L2 contraction. Large uniform balls attain the norm of M.')
    emit('alpha, sharp C_M, universal alpha+C_M, floor even with exact bare Pauli residual:',alpha,cm,cap,floor)
    emit('min,max M/additive squared-profile envelope on [0.4,0.9] x [0.4,1.0]:',r0,r1)
    emit('archived h geometric mean: worst residual deficit, theta,u, required, supplied, additive (2u units):',*archived_geometric_mean())
    rays,energy,share=price_bank()
    emit('archived atomic objective, mixed energy fraction, shell Fourier minimum:',energy,share,sinc_floor())
    emit('single disjoint-level shell bank: count, max price/cap, w,d,Rlow,Rhigh:',len(rays),*rays[0])
    D=discrete_pairs()
    k=np.geomspace(.14,2.1,50)
    price,amp=sign_price(*D,k,2026)
    c12=radial_mark_price(amp,k,*continuous_pairs(12))
    c24=radial_mark_price(amp,k,*continuous_pairs(24))
    emit('variable signed marks, 50 nodes: grid price/cap, binned quadrature orders 12 and 24:',price,c12,c24)
    print('Ratios greater than 1 violate a universally valid pair constraint. Changing the witness changes the price.')
    model=BinnedPairs()
    emit('binned archive: objective, stored worst eigenvalue, stored strict lower bound:',*model.metadata)
    emit('small-radius mixed slice: theta cutoff, epsilon max, binned E/eps^2, fine-layer example (theta=.7):',*small_radius(model))
    print('Lebesgue differentiation forces the fixed-density mixed coefficient to tend to zero; the finite-period examples preclude a uniform rate.')
    print('\n[Orbital three-point constraints and 3D triangle geometry | triangles.py, triangle_extension.py, verify_cut.py]')
    best,schur=search(*D)
    opt,opt_spec=optimize_continuous(model)
    spec=best[1]
    emit('single triangle: best atomic fermionic ratio, price on binned model, largest sampled atomic Schur ratio:',best[0],model.price(spec),schur[0])
    emit('atomic triangle parameters A_low,A_high,B_low,B_high,ell,penalty:',*spec[0],*spec[1],*spec[2:])
    emit('continuously tuned binned trial ratio, A_low,A_high,B_low,B_high,ell,penalty:',opt,*opt_spec[0],*opt_spec[1],*opt_spec[2:])
    edges=[.06,.13,.26,.38,.49,.52,.72,.94,1.5,2.5]
    print('Common three-vertex extension: side lengths (1,1,2)/s, edges',edges,'plus unobserved label.')
    print('Maximum multiplier of all prescribed pair masses (1 means unscaled). Column order: counts only, Schur tangents, orbital tangents.')
    for name,ordered in [('atomic',atomic_ordered(D)),('binned',model.ordered)]:
        emit(name+':',*(extension(edges,2.,ordered,mode) for mode in ('geometry','schur','fermion')))
    cut=DualCut(edges,2.,model.ordered)
    exact_lo,exact_hi=exact_witness_price(cut)
    emit('rounded dual: continuum cap before normalization, worst local repair, binned score/cap, rigorous lower and upper score/cap:',
         cut.cap,cut.repair,cut.observed(model.ordered),exact_lo,exact_hi)
    print('The rational inequality excludes the saved binned witness. Coefficients are rounded to 1e-12; '
          'all label triples are checked by exact fractions and upward sqrt. Gaussian bin contributions use rational enclosures.')
    emit('same cut on UEG and Lane-Emden, Lane-Emden integration refinement difference:',*benchmark_cut(cut))
    emit('3D cloud: extreme occupations, extreme cell masses, X/I, single triangle/cap, signed marks/cap, rounded cut/cap, product carrier/cap:',
         *cloud(spec,amp,k,cut))
    print('\n[Direct RDM bounds | continuum.py and projection.py]')
    emit('rank-two Haar scalarization: universal bound; two-electron uniform-ball d=D/I and upper estimate:',*haar(c1))
    print('Haar fourth moment gives X/I<=min(d,(18/7)*C1-d) at rank two. This estimate exceeds target on a realizable density.')
    emit('five-ball pentagon: Schur s,t, triangle s,t, Schur C, triangle C, spectral+triangle C, attained circulant C:',*pentagon())
    emit('three half-filled ball modes: Schur+triangle optimum, exact contraction optimum:',*three_balls())
    print('Each ball model restricts the RDM to the normalized constant orbital per ball. All Coulomb self and mutual integrals are continuum values.')
    emit('four-copy projection: original X/I, projected X/I, idempotence residual:',*replica_check())
    print('Separated Fourier replicas reduce arbitrary mixed contractions to the all-rank projection problem without changing the within-copy blocks.')
    print('\n[Joint exchange refits | refit.py and joint.py]')
    print('Finite exchange grid 31 x 103, independent rectangle-midpoint check 30 x 102. '
          'The tighter 14-modulation checkpoint in the task has no saved matrices here; the supplied input archive has eight modulations.')
    arrays=grid_arrays()
    results,nrays=full_refit([cut],arrays=arrays)
    emit('independently variable exchange rays:',nrays)
    print('Adaptive dual: round, added columns, grid C, largest midpoint residual, theta,u.')
    for row in (results[0],results[-1]):
        emit('refit:',*row)
    print('Complete LPs for specified mark bins and tangent bank: '
          'grid C, max primal violation, variables, inequalities, max midpoint residual, theta,u.')
    values=[]
    for name,row in joint_runs(arrays):
        emit(name+':',*row)
        values.append(row[0])
    from triangle_support import common_shapes
    trip=common_shapes(arrays)
    emit('three shapes with exact orbital support: iterations, grid lower and upper, vertex repair, support planes, max midpoint residual, theta,u:',*trip)
    values.append(trip[2])
    best_grid=min(min(values),results[-1][2])
    assert all(row[2]>=1.0918172 for row in results)
    emit('best tested enlarged grid C, F_x, excess above target:',best_grid,best_grid/ueg,best_grid-TARGET)
    print('verdict: both stored witnesses can be excluded. The optimized pair mass can move. '
          'Every tested joint grid objective remained above the target; positive independent-grid residuals prevent a continuum exchange certificate.')
    print('unresolved: the arbitrary-density C<=1.174*C_Dirac inequality; richer triangle shapes, finer tangents and the complete orbital feasible set.')
    print('PASS: all requested continuum calibrations and nonuniform 3D cloud checks completed.')



def extended():
    from marked_triangle import MarkedTriangle,mark_bank
    from modulated import solve_modulated
    print('\n[Single marked interval and matched 14-modulation refit]')
    print('For J=[.064,.070) mark each vertex by A_i=1_{a_i/s in J}. At sides (1,1,2)/s the short pair '
          'rewards have coefficient 1, the long marked-marked coefficient is -3/5, the long singly marked '
          'coefficient is at most 5/24. Vertex cost is A1+(5/24)*(A0+A2). See marked_triangle.py for all cases.')
    D=discrete_pairs()
    binned=BinnedPairs()
    q=MarkedTriangle()
    bound=exact_witness_price(q)
    emit('explicit cut: atomic ratio, binned ratio, rational binned enclosure:',
         q.observed(atomic_ordered(D)),q.observed(binned.ordered),*bound)
    emit('explicit cut: UEG, Lane-Emden, last integration refinement difference:',*benchmark_cut(q))
    k=np.geomspace(.14,2.1,50)
    v=sign_price(*D,k,2026)[1]
    spec=search(*D)[0][1]
    cloud_values=cloud(spec,v,k,q)
    emit('explicit cut on the physical nonuniform 3D cloud:',cloud_values[-2])
    print('This narrow J cut vanishes on the entire requested mixed rectangle: min(theta*u)=.16 exceeds 2*max(J)=.14.')
    bank=mark_bank()
    records=[]
    for f in bank:
        records.append((f.observed(binned.ordered),f.observed(atomic_ordered(D)),f.edges[1],f.edges[2]))
    targeted=[r for r in records if r[2]>=.2 and r[3]<=1.]
    emit('interval bank count; best binned ratio with J inside [.2,1], its atomic ratio, J endpoints:',len(bank),*max(targeted))
    edges=[.06,.13,.26,.38,.49,.52,.72,.94,1.5,2.5]
    pooled=DualCut(edges,2.,binned.ordered)
    warm,baseline,aug=solve_modulated([pooled,*bank])
    emit('14 modulations: common 45-round warm grid objective:',warm)
    emit('matched additional 45 rounds, baseline: grid C, active-bank size, nonlocal columns, largest midpoint residual, theta,u:',*baseline)
    emit('matched additional 45 rounds, augmented: grid C, active-bank size, nonlocal columns, largest midpoint residual, theta,u:',*aug)
    assert min(baseline[0],aug[0])>=1.0918172
    emit('augmented F_x and C minus target:',aug[0]/calibration()[0],aug[0]-TARGET)
    if aug[0]>TARGET:
        print('final verdict: tested 14-modulation refit remains above the threshold. The explicit fixed triangle '
              'inequality rigorously excludes the archived continuous witness. Universal exchange bound unresolved.')
    else:
        print('subtarget grid fit; continuum verification required, largest midpoint residual reported above.')


if __name__=='__main__':
    if '--extended-only' not in sys.argv:
        core()
    if '--core-only' not in sys.argv:
        extended()
