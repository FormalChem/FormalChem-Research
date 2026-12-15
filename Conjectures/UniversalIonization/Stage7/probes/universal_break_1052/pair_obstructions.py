"""Exact obstructions to closing angular removal with 1-RDM data plus the virial identity.

Take four translates of the same normalized smooth radial orbital of support
radius h. Pair determinants with disjoint sets of occupied orbitals have no
one-body transition matrix. On disjoint configuration supports there are no
cross terms for multiplication observables. Newton gives 1/d exactly between
the unweighted orbital densities and 1/r_i for the nuclear expectation.
At a common dilation L=-2T/V both states satisfy 2T+V=0. Their weighted
pair gap dilates by L^(s-1). They are not asserted to be eigenstates.

For the two-body removal weight w_i=r_i^s(1+eps*u_i.u_j), spectator IMS
contains |grad_j sqrt(w_i)|^2=r_i^s eps^2(1-t^2)/(4 r_j^2(1+eps*t)).
At perpendicular directions it cannot be bounded by C r_i^(s-2) uniformly.
For positive one-body weights a universal homogeneous repulsion inequality
linear in w and invariant under simultaneous rotations can be Haar-averaged
with no loss in its guaranteed constant. This last observation does not
apply to relative-angle multipliers.
"""
from fractions import Fraction as F
from pathlib import Path
import json

def main():
    h=F(1,10000)
    xyz=[(1,0,0),(2,0,0),(2,F(3,4),0),(3,0,0)]
    def d2(i,j): return sum((x-y)**2 for x,y in zip(xyz[i-1],xyz[j-1]))
    assert d2(1,2)==d2(2,4)==1 and d2(1,3)==d2(3,4)==F(25,16)
    rep=(1+F(4,5))/2
    attraction=(1+F(1,2)+F(1,3)+F(1,3))/2
    assert attraction>rep and 4*h<1
    # W=(r_i^s+r_j^s)/|x_i-x_j|, 4<=s<=5. Each occupied pair has d>=1.
    # |x_i|<4 and |r_i^s-r_i(center)^s|<=5*4^4*h.
    err=2*5*4**4*h/(1-2*h)+2*4**5*2*h/(1-2*h)
    gap=(3**4-1)*(1-F(4,5))/2
    assert gap-2*err>6
    eps=F(1,2)
    out=dict(centers=[[str(t) for t in row] for row in xyz],support_radius=str(h),
             states=[[[1,2],[3,4]],[[2,4],[1,3]]],superposition_amplitudes='1/sqrt(2)',
             common_natural_occupations=['1/2']*4,common_pair_energy=str(rep),
             nuclear_attraction_per_Z_lower=str(attraction),kinetics_equal=True,
             virial_scale='L=-2*T/V for both states, Z>=1',
             weighted_observable='(r_1^s+r_2^s)/|x_1-x_2|',
             pre_dilation_weighted_gap_lower=str(gap-2*err),powers=['4','43/10'],
             separation_obstruction='1-RDM and scalar virial do not determine the weighted 2-RDM',
             multiplier='r_i^s*(1+eps*u_i.u_j)',eps=str(eps),
             perpendicular_spectator_IMS_over_r_i_power_s_minus_2=f'{eps**2/4}*(r_i/r_j)^2',
             positive_one_body_weight_reduction='Haar average preserves every universal inequality linear in the weight',
             bound_state_counterexample=False)
    Path(__file__).with_name('pair_obstructions.json').write_text(json.dumps(out,indent=2)+'\n')
    print('common pair energy',rep,'weighted gap >',gap-2*err)
if __name__=='__main__': main()
