"""Run all certificate checks with fresh processes built by replay.sh."""
from fractions import Fraction as F
import sys

from certify_laguerre import (STAGE4, continuum, cube_sign, decimal, negative_tests,
                              pi_interval, require, strict, write_json)
from point_arb import audit
from primal_bounds import main as check_primal
from radial import holdout


def run():
    old = strict(STAGE4)
    prev_lo,prev_hi = F(old['lower_exact']),F(old['upper_exact'])
    require(prev_hi==F(1089990532194506022268754956572329156481010244242615211,
                       996920996838686904677855295210258432000000000000000000),'baseline')
    z = strict('record_cert.json')
    negatives = negative_tests(z)
    corners = audit(z)
    proof = check_primal(False)
    lo = F(proof['E_lower_exact'])
    grids = holdout(z)
    for a in grids:
        print('holdout',a['shape'],'positive deficit',a['positive_deficit'],flush=True)
        require(a['positive_deficit']==0.,'holdout failure')
    hi,coverage = continuum(z)
    require(prev_lo<lo<=hi<prev_hi,'exact bracket did not improve')
    p,q = pi_interval()
    target = list(map(F,old['target_interval']))
    require(32*q*1000**3*target[0]**3 < 81*1174**3 < 32*p*1000**3*target[1]**3,'threshold')
    left,right = cube_sign(lo),cube_sign(hi)
    verdict = 'M1_CERTIFIED_BELOW_PS' if right<0 else 'M1_REFUTED' if left>0 else 'UNDECIDED'
    # The search trace is diagnostic. Neither it nor any finite-grid score
    # contributes to the certified endpoints or the threshold comparisons.
    trace = strict('pricing.log')
    require(trace[0]['solver']=='Clarabel' and trace[-1]['solver']=='HiGHS','search trace')
    info = dict(clarabel_steps=sum(x['solver']=='Clarabel' for x in trace),
                subspaces=trace[0]['blocks'],last_pricing=trace[-1],
                laguerre_orders=[2,4,6],omega_count=81,omega_range=[0,20],
                grid=[189,431],converged=False,diagnostic_only=True,source='pricing.log')
    primal = strict('primal_audit.json')
    result = dict(verdict=verdict,scope='full M1 method only',side_of_target_known=verdict!='UNDECIDED',
                  lower_exact=str(lo),upper_exact=str(hi),bracket_exact=[str(lo),str(hi)],
                  lower=decimal(lo,36),upper=decimal(hi,36,True),continuum_upper_rounded=decimal(hi,12,True),
                  bracket_width_exact=str(hi-lo),bracket_width_upper=decimal(hi-lo,24,True),
                  target_interval=old['target_interval'],
                  comparison=dict(polynomial='32*pi*1000^3*r^3-81*1174^3',pi='Machin, 32 alternating terms',
                                  lower_sign=left,upper_sign=right,upper_lt_1_09320=hi<F('1.09320')),
                  stage4=dict(lower_exact=str(prev_lo),upper_exact=str(prev_hi),
                              gain_lower_exact=str(lo-prev_lo),gain_upper_exact=str(prev_hi-hi),
                              gain_lower_floor=decimal(lo-prev_lo,36),gain_upper_floor=decimal(prev_hi-hi,24)),
                  dual=dict(verification='VERIFIED',scope='all densities, Hermitian Mellin extension',
                            laguerre='d! L_d^(1/2), d<=12',arithmetic='C++17 x86-64 SSE2 FE_UPWARD + Python Fraction',
                            continuum=coverage,point_audit=corners,offset_holdouts=grids,
                            negative_tests=negatives,search=info,
                            probe_reconstruction=dict(cpp='dyadic factor export from original rays and refined hats',
                                                      arb='original NPZ dyadics before export, exact archive')),
                  primal=dict(verification='VERIFIED',input='primal_audit.json',full_spectrum=proof,
                              new_sdp_feasible=False,compact_arb_rejections=primal['compact_arb_rejections']),
                  resources=dict(cpu_only=True,cpp_threads=2,OMP_NUM_THREADS=2,OPENBLAS_NUM_THREADS=2,
                                 MKL_NUM_THREADS=2,replay_command='bash replay.sh verify'),
                  not_run=['unrestricted optimum proof','Lean verification of this bracket','GPU','Slurm'])
    write_json('.work/verified.json',result)
    if sys.argv[1]=='issue':
        write_json('summary.json',result)
    require(strict('summary.json')==strict('.work/verified.json'),'summary mismatch')
    print('Stage 4 strict improvements PASS')
    print('lower_exact',lo)
    print('upper_exact',hi)
    print('cube signs',left,right)
    print(verdict,result['lower'],result['upper'])


if __name__=='__main__':
    run()
