"""Probe-7B3. Run with python -B run.py, or --replay to keep saved trial coefficients."""
import argparse
from fractions import Fraction as F
from importlib.metadata import version
import json
from pathlib import Path

import angular
import neutral
import atom
import regions
import riccati

HERE = Path(__file__).resolve().parent
SUMMARY = HERE/'summary.json'
U = F('-14.6602184555779')


def read(path):
    return json.loads((HERE.parent/path).read_text())


def collect(saved=None):
    old = read('stage6_be2m_probe/results.json')
    old_U = F(old['threshold_upper']['rational'])
    pair6 = old['route1']['pair']
    replay6 = atom.temple(pair6['terms'])
    if F(replay6['lower'])!=F(pair6['lower']):
        raise ArithmeticError("Stage 6 Temple replay")
    paired = neutral.paired()
    if F(paired['mass'])<=0 or F(paired['energy'])>U:
        raise ArithmeticError("Be Rayleigh quotient")
    compact, pair = [atom.temple(saved[name]['terms']) if saved else atom.compact(deg)
                     for name,deg in [('core_small',3), ('core',10)]]
    E2 = F(pair['lower'])
    gap = atom.core.ionization(E2,U)
    print('Be U',float(U),'E2 >=',float(E2),'E3-E4 >=',float(gap['gap']),flush=True)
    bulk = [atom.absolute(k) for k in (3,4)]
    radii = regions.order_gaps(pair,U)
    print('exterior gaps', [float(x['gap']) for x in radii],flush=True)
    comparison = riccati.comparison(U,radii)
    print('scaled screen ceiling',float(comparison['any_split_margin_at_most']),
          'box ceiling',float(comparison['any_split_box_margin_at_most']),flush=True)
    z = saved['weighted']['coefficients_micro'] if saved else None
    weighted = angular.certify(U,z=z)
    if weighted['global_margin_Ha'] is None:
        raise ArithmeticError("weighted comparison failed")
    d = -F(weighted['global_margin_Ha'])
    fixed = regions.fixed(pair,U,gap['gap'],d)
    wide = regions.wide(pair,U,d)
    adaptive = regions.adaptive(wide,d)
    for part in [fixed,wide]:
        print(part['ramp'],[round(float(row['margin']),10) for row in part['rows']],flush=True)
    print('exterior coefficient',float(adaptive['exterior_coefficient']),
          'compact',float(adaptive['compact']),flush=True)
    print('weighted residual',float(weighted['weighted_residual']),'E6-E5 >=',-d,flush=True)
    bench = read('li5_p2_breakthrough/bench_compact_results.json')
    proto = read('stage6_li5_uncond_probe/proto_cert_bench.json')
    sample = bench['measurements']['packed50']
    estimate = {n:n*sample['wall_s_per_leaf']/8/3600 for n in (10000,1000000)}
    return dict(
        probe="Stage 7 Wave 0 Probe-7B3",Z=4,N=6,energy_unit="Ha",
        verdict="NO-GO",status="partial",Nc4_le_5_proved=False,
        sources=dict(Temple="stage6_be2m_probe/core.py and stage5_he3_verify_probe/verify.py",
            STO="stage5_be2m_and_2p_probe/sto.py and stage6_li5_uncond_probe/exact.py",
            sectors="stage5_be2m_and_2p_probe/results.json D1b, stage6_be2m_probe/exterior.py",
            radial="stage5_be2m_and_2p_probe/bound.py and be_dianion_breakthrough/radial.py",
            riccati="stage6_li5_uncond_probe/seams.py reading LithiumDianion/Li5RiccatiData*.lean",
            cost=["li5_p2_breakthrough/bench_compact_results.json","stage6_li5_uncond_probe/proto_cert_bench.json"]),
        reference="E_j = E(4,j). All physical margins compare with E5. The fixed ramps and the adaptive split are distinct partitions.",
        scope="Exact rational and outward-rounded arithmetic for the indicated continuum arguments. No Lean proof. The strict uniform physical gap is impossible by escape. Even equality of infima alone would not exclude a threshold eigenstate.",
        baseline=dict(HEAD="46014e9213ff43973607304d55d6470dc1daea5f",file="stage6_be2m_probe/results.json",U=old_U,E2=F(pair6['lower']),
                      fixed_margins=[r['margin'] for r in old['route1']['fixed_R6_R12']],
                      adaptive_far_floor=old['route1']['adaptive']['far_floor'],
                      global_margin=old['best_relative_lower']['rational']),
        global_bounds=dict(E6_minus_E5=[-d,0],binding_energy=[0,d],
                           deficit_reduction=-F(old['best_relative_lower']['rational'])-d,
                           all_regions_strictly_positive=False,
                           uniform_positive_impossible="E6 <= E5 by sending one electron to infinity. A localized positive weight may tend to zero."),
        Be_two_csf=neutral.two_csf(),Be_pair_CI=paired,threshold_upper=U,
        threshold_improvement=old_U-U,core=pair,core_small=compact,
        bare_core_recovery=E2+16,absolute_cores=bulk,relative_E3_minus_E4=gap,
        sphere=dict(dValues=regions.DVAL,d6_exact="3/2+6*sqrt(2)",d5_is_lower_only=True),
        ordered_exterior=radii,fixed_6_12=fixed,fixed_70_102=wide,adaptive=adaptive,
        weighted=weighted,scaled_riccati=comparison,
        tetrahedron=dict(coefficient="3*sqrt(6)-8",
            interval=riccati.enclose(3*riccati.arb(6).sqrt()-8),
            scope="Coefficient of R^(p-1) in the reduced weighted form after dropping the five-body remainders, with two pinned particles. No Hartree interpretation. The third moment grows quadratically on this escape but vanishes at the compact witness."),
        cost=dict(Lean="not_run",six_dimensional_tree="not_run",
            fixed_scaled_screen="No finite tree can prove the requested separated margin for this screen. A different screen has unknown size.",
            radial_cells_per_level=weighted['mesh_cells'],radial_levels=len(weighted['sturm']),
            angular_Bernstein_leaves=weighted['gram']['leaves'],
            Li5_checkpoint_leaves=bench['tight']['total'],Li5_sample_count=sample['batch_leaves'],
            Li5_sample_wall_s=sample['wall_s'],Li5_sample_wall_s_per_leaf=sample['wall_s_per_leaf'],
            hypothetical_8_slot_hours_by_leaf_count=estimate,
            timing_scope="Linear scenarios at the sampled Li5 packed50 rate only. Excludes imports and assembly. Neither an observed Be time nor a projected Be tree size.",
            Li_STO_arithmetic_only=dict(kernels=proto['unique_radial_kernels'],wall_s=proto['wall_s']),
            Be_STO_kernel_count=paired['unique_radial_coulomb_integrals'],under_30s="unknown"),
        reductions=dict(
            core="Use Z=4, a=39/10 and the singlet polynomial in (s,t,u). The variance coefficients multiply 1, log 2 and pi squared. H+10 is nonnegative off at most one direction by Pauli filling. Use mean - variance_upper/(-10-mean).",
            absolute="Stage 5 Laplace proposals 3_0 and 4_0 with zero boost, no IMS and a Neumann split at 64. The far lower bound exceeds every used floor. The first p bound covers all higher angular momenta.",
            sectors="IMS subtracts squared cutoff derivatives. k=2 in [6,12] pays min((1/9+I/6)s,2(4/9+I)) through the penalized Temple estimate, with I=(355/113)^2/200. Outer Sturm floors include exterior IMS. k=3 uses the disjoint addition estimate. k=4,5 use E4>=E5 or E5 itself. k=6 uses the full relative comparison and pays 6I.",
            exterior="The j-th ordered exterior has at most j-1 transition coordinates. For k=j-1 the outer domain starts at b. Charge q, radius R, field lambda,sigma give cost m(lambda^2/2+lambda(sigma-1)^2/R) + max_i((q-lambda sigma^2)i-d_i)/R by the sphere and harmonic exterior argument of RealLi5Exterior. At k=2,j=3 the penalty is min(4s/b^2,4/b).",
            adaptive="Use the Stage 6 maximum-radius and fourth-smallest-radius decomposition with the new angle grid in regions.py. Only k<=3 occur on the far branch. On the complementary branch remove either of the two largest labels symmetrically, as in Stage 6. The exterior net weight is coefficient/max_radius. The compact lower margin pays the max-radius cutoff.",
            identity="F^2=beta+sum r_i^(3/2), L=H6-E5+d. Expand F L F as beta L + sum f_i L f_i + (|grad F|^2-sum |grad f_i|^2)/2 with f_i=r_i^(3/4). Remove H5>=E5 in each f_i term. Bound |grad F|^2/2 >= 3 lambda sum sqrt(r_i)/4 - 3 lambda^2 F^2. The beta part uses E5<=U.",
            angular="For each harmonic degree use the separate Barta square and PSD estimate in angular.py. X=sum r_i. The root of 1-t=X C_l t^2/(l(l+1)theta_l) is convex. Its tangent at X0, multiplied by sum sqrt(r_i), yields the stored gamma increment and d cost. No ordered moments enter this global comparison.",
            radial="After u=r psi and division by beta, kinetic coefficient (1+r^(3/2)/beta)/2. Potential -4/r+W_Laplace+L/r^2 + (D r^(3/2)-G sqrt(r)+((1-theta)L-3/16)/sqrt(r))/beta with L=ell(ell+1)/2. Stage 6 Laplace minorant, cell curvature and integer LDL. The tail uses y exp(-2y)<=1/5. Occupy two s0, two s1 and two min(s2,p0). Positive beta(occupation-constant-U+D0) gives E6>=E5-d by density since F>=sqrt(beta).",
            obstruction="Use the same angular orientation law independently of the individual radii in the sorted box. The two core directions have dot -1/10 and undergo a common Haar rotation. The outer four have one pole and an equatorial triangle, permuted uniformly. Rowwise concavity bounds the maximal Barta gains by 1/99 and 3/4 per unit of angular budget. The third moment vanishes throughout the box, so subdividing it cannot restore a positive separated margin.",
            riccati="r_Li=4r/3, beta=45/32 and S_Be(r)=S_Li(4r/3) preserve Li5 radial forms. The geometry requires the opposite sign of S. Weighted margins are not physical energy margins. The angular upper witness even gives the full angular budget separately to both split terms. The witness applies only to the scaled screen with the specified moments and field class."),
        reproducibility=dict(command="PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python -B run.py",
            replay="With the same environment use python -B run.py --replay. Reconstruct rational trials and radial thresholds without updating the output.",
            packages={k:version(k) for k in ('python-flint','gmpy2','numpy','scipy')}),
        not_run=["Lean compilation or kernel check", "six-dimensional tree generation",
                 "optimization over all screens", "threshold eigenstate exclusion", "N>=7 Lean bridge"])


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay',action='store_true')
    args = parser.parse_args()
    saved = json.loads(SUMMARY.read_text()) if args.replay else None
    result = collect(saved)
    data = json.dumps(result,default=str,indent=2,allow_nan=False)+'\n'
    if args.replay:
        if json.loads(data)!=saved:
            raise ArithmeticError("saved ledger differs from reconstruction")
        print('exact replay matched')
    else:
        SUMMARY.write_text(data)
