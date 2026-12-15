"""Replay Stage 7 universal probes. Run Python with -B and bytecode disabled.
Use upgrade.py separately for the slower floating-point dictionary search.
"""
import os
for var in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','RAYON_NUM_THREADS'):
    os.environ[var]='1'
import json
from fractions import Fraction as F
from pathlib import Path
import candidate
import finite
import upgrade
import radial
import screening
import zonal

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[4]

def tools():
    return dict(repo_lean=(ROOT/'lean-toolchain').read_text().strip(),
        inspected='local source only, no builds or dependency changes',
        sos=dict(rev='fb7ae41',lean='4.33.1',mathlib='4.33.1',tactics=['sos','sos?','sos_witness'],
          deps=['CSDP FFI','HexMvPoly','BLAS/LAPACK'],
          lemmas=['Certificate.checks','sos_sound','sos_strict_sound','sos_infeasible_sound'],
          use='Generate rational LDL or weighted polynomial squares externally. Replay using ring, positivity and sq_nonneg or a domain-specific kernel checker. Frozen sos_witness still imports SOS.'),
        leancert=dict(rev='fe6aa49',lean='4.36.0',mathlib='4.36.0',tactic='leancert',
          lemmas=['evalIntervalDyadic_correct','evalIntervalAffineChecked_correct','evalIntervalRefined?_correct'],
          use='Reuse dyadic, Taylor remainder and subdivision ideas in existing IntervalArith, WaveGrid and FourChannelArith. Keep native_decide and sorry-bearing interfaces outside the proof chain.'),
        tracks={'7A':'He three-body: rational block LDL and local polynomial positivity, no infinite-complement estimate from a finite Gram matrix.',
                '7B-1/7B-3':'Li lower: isolate scalar spectral and Schur bounds by interval methods. Be dianion: Gram geometry and Bernstein box residuals. Track numbering inferred only at group level.',
                '7B-2':'Use existing FourChannel.checkWaveCert_sound directly with a new dictionary. Rational convolution for the arbitrary-weight barrier. No interval tactic supplies analytic screening.'},
        verdict='NO-GO direct imports without dependency changes. GO offline certificates with existing kernel primitives.')

def main():
    A=radial.run()
    print('global radial obstruction',A['refined']['kappa_upper'],A['refined']['trials'],flush=True)
    A.update(zonal=zonal.run(),verdict='NO-GO for 1.04 via the universal radial quotient. GO for the unrestricted radial obstruction.',
             scope='nonnegative finite radial f nonzero at a positive radius, universal geometry inequality over all admissible trials, no extra state constraints',
             status='rational shell coefficients and finite Gram checks passed, asymptotics analytic, Lean not_run')
    B=screening.run()
    B.update(verdict='GO for staged formalization of the radial Hartree comparison. NO-GO for a short proof from scalar energy brackets.',
             expected_reuse=['normalized_threshold_ground_state','ground_state_virial_filling','finite_slice_pauli','Slater.variational','hpsSphere_newton','real_hvz_mono'],
             critical_work='Graph-domain finite frames, rotational trial averaging, Coulomb positivity/duality, exterior removal, localization and cube filling remain unformalized.')
    k=F(candidate.KAPPA)
    wave=upgrade.wave
    print('replaying old grid',flush=True)
    baseline=wave.replay_baseline()
    print('replaying new grid',flush=True)
    cert=wave.path(F(89,20),k,candidate.TERMS)
    next_k=k+F(1,10**6)
    above=wave.path(F(89,20),next_k,candidate.TERMS)
    if not cert['pass_wave'] or above['pass_wave']:
        raise ArithmeticError('unexpected path result')
    print('wave',cert['kappa'],cert['steps'],cert['transitions_checked'],flush=True)
    C=finite.run(k)
    C.update(s='89/20',baseline_packed_rows=baseline['matching_packed_rows'],candidate=cert,
             next_grid_value=dict(kappa=str(next_k),**above),
             search=dict(dictionary='candidate.py',heuristic='upgrade.py dual-frequency search',floating=candidate.SCORE,
                         failures=['aggressive constraint pruning lost convergence','an unfiltered frequency 170.7 failed goodRotation and was excluded before re-solving'],
                         resolution='1e-6 local, no global optimality claim'),
             virial_pair=finite.virial(k,False),virial_ball=finite.virial(k,True),
             virial_base_k=[finite.virial(finite.BASE,ball)['uniform_limit'] for ball in (False,True)],
             decision='GO scalar reoptimization with existing Lean inputs. Optional four-channel update. GO ball estimate if Coulomb positivity work is funded.',
             finite_scope='Bounds for Z=1..118 with a rational first excluded N for each virial variant. No claim of saturation or a Z<=73 stability theorem.',
             four_channel_work_ratio=cert['transitions_checked']/baseline['transitions_checked'],
             status='Python integer replay and rational inequalities passed. New Lean certificates and all new analytic claims not_run.')
    D=tools()
    obj=dict(probe='Probe-7B2',baseline='46014e9213ff43973607304d55d6470dc1daea5f',
             reproduction='PYTHONDONTWRITEBYTECODE=1 python -B run.py',A=A,B=B,C=C,D=D)
    (HERE/'summary.json').write_text(json.dumps(obj,indent=2,ensure_ascii=False,allow_nan=False)+'\n')
    print('B',B['candidate'],B['totals_estimate'],flush=True)
    print('C',C['uniform'][1],flush=True)
    for z in [73,74,118]:
        print('Z published optimized pair ball',z,*C['integer_curve'][z-1][1:2],C['integer_curve'][z-1][4],
              *(C['virial_'+mode]['witnesses'][z-1]['exclude']-1 for mode in ('pair','ball')))
    print('D',D['repo_lean'],D['sos']['lean'],D['leancert']['lean'])

if __name__=='__main__':
    main()
