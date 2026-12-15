"""Exact arithmetic for the neutral cap, exterior gaps, and escape witnesses."""
from fractions import Fraction as Q
import json
from math import comb, isqrt
from pathlib import Path

from he4_geometry import B, BETA, D, OUTER_C, RATE, TARGET, tail_bound
from li5_spectral_upper import UPPER as LI_LEVEL_UPPER
from helium_trial import MONOMIALS, forms
import li5_radial as li

HE_TRIAL = tuple(map(Q, ("1","3221/10000","-271/5000","-491/5000","101/2500",
                        "1329/10000","133/10000","-23/5000")))
U_HE = Q("-2.903")
DVALUES = tuple(map(Q, ("0","0",".5","1.73205","3.674234","6.324555")))


def regional(n,z,k,outer,cap,lam,sigma):
    assert 0 <= k < n and outer > 0 and cap > 0 and lam >= 0 and sigma >= 1
    assert all(DVALUES[i]**2 <= Q(comb(i,2)**2*(i-1),2*i)
               for i in range(2,n+1))
    charge = z-lam*sigma**2-k*outer/(outer+cap)
    return (Q(k*z*z,2)+(n-k)*(lam**2/2+lam*(sigma-1)**2/outer)
            +max(charge*i-DVALUES[i] for i in range(n-k+1))/outer)


def li_gaps():
    gap_rows = json.loads(Path("li5_collective_strong_.47.json").read_text())[-1]["gaps"]
    result = []
    for row,b,d in zip(gap_rows,li.B,li.D):
        order = int(row["j"])
        assert b == Q(row["b"]) and d == Q(row["d"])
        a = Q(row["a"])
        costs = []
        for k,(lam,sig,stored) in enumerate(row["regional"]):
            r = b if k == order-1 else a
            cost = regional(5,3,k,r,b,Q(lam),Q(sig))
            assert cost == Q(stored)
            costs.append(cost)
        ims = Q(355,113)**2/(8*(b-a)**2) if order==2 else Q(0)
        assert ims == Q(row["ims"])
        bound = -li.U-max(costs)-ims
        assert 0 < d <= bound
        result.append(dict(j=order,b=str(b),d=str(d),inner_ims_radius=str(a),
                           ims=str(ims),exact_available_gap=str(bound)))
    return result


def he3_escape():
    # For the tent h(t)=min(t,L-t) on [0,L], the outer radial factor is
    # r^(-3/2) h(log(r)) up to normalization and a spatial dilation.
    # Norm and derivative quotient are computed in the log radius.
    # The nuclear and mixed-pair terms cancel at leading order by Newton's theorem.
    L = Q(8)
    norm2 = 2*(L/2)**3/3
    derivative2 = L
    weighted_residual = Q(-3,8)+derivative2/(2*norm2)
    assert weighted_residual == Q(-9,32)
    return dict(case="He3",radius_moments=[1,2],weighted_form_infimum_upper="-3/8",
                finite_tent_log_width=str(L),finite_tent_outer_residual=str(weighted_residual),
                required_conditions=["alpha >= 0","beta > 0","U >= E(2,2)",
                                     "each used exterior gap is valid","moment rates nonnegative"])


def sqrt_bounds(q):
    grid = 10**10
    k = isqrt(q.numerator*grid**2//q.denominator)
    lo,hi = Q(k,grid),Q(k+1,grid)
    assert lo**2<=q<hi**2
    return lo,hi


def li_simplex_upper(r):
    # Rank-four Gram matrix: diagonal one and every off-diagonal -1/4.
    # In a regular simplex sum(n_i)=0, so the projected angular derivative vanishes.
    # The coefficient 2 in the Laplacian term still belongs to the physical S^2
    # expression being extended algebraically to the rank-relaxed Gram slice.
    assert r>0
    dist_lo,_ = sqrt_bounds(Q(5,2)*r*r)
    slope_lo,_ = sqrt_bounds(2*r*r)
    a = 2*r*r
    prefactor = 1+li.BETA/r**2
    h = 1+2/r**2
    k_raw = (a+2)*r*r/(2*li.THETA*a*slope_lo*h)
    k = Q(".85")*k_raw/(Q(".85")+k_raw)
    angular = 5*li.THETA*prefactor*k
    repulsion = 10*(a+li.BETA)/dist_lo
    m = sum(lam*(max(0,r-b)**2-min(1,max(0,(r-b+li.RAMP)/li.RAMP))/(2*d))
            for b,d,lam in zip(li.B,li.D,li.RATE))
    return repulsion+angular-15*r-5*li.PROBLEM.screen(r)+m


def li_orthogonal_upper(a,b):
    # Choose e_1,...,e_5 in R^5 and radii a,a,a,a,b.  All off-diagonal Gram
    # entries are zero; t_i=0 and each |S_i|² is a sum of k_ij².
    assert 0<a<b
    def pair(r,s):
        squared_dist = r*r+s*s
        low,high = sqrt_bounds(squared_dist)
        h = 1+1/r**2+1/s**2
        k_raw_lower = (squared_dist+2)*r*s/(2*li.THETA*squared_dist*high*h)
        return (squared_dist+li.BETA)/low, Q(".85")*k_raw_lower/(Q(".85")+k_raw_lower)
    aa,k_aa = pair(a,a)
    ab,k_ab = pair(a,b)
    angular_upper = -li.THETA/2*(4*(1+li.BETA/a**2)*(3*k_aa**2+k_ab**2)
                               +4*(1+li.BETA/b**2)*k_ab**2)
    moments = sum(lam*(max(0,a-c)**2-min(1,max(0,(a-c+li.RAMP)/li.RAMP))/(2*d))
                  for c,d,lam in zip(li.B,li.D,li.RATE))
    return (6*aa+4*ab+angular_upper-3*(4*a+b)-4*li.PROBLEM.screen(a)
            -li.PROBLEM.screen(b)+moments)

def li_far_tail(cutoff):
    # 2 inner and 3 outer radii. The homogeneous mixed terms give
    # sum_outer(2*r)-sum_inner(3*r), before nuclear attraction.
    assert li.BETA>=2 and li.THETA>0
    kcap = Q(".85")
    # For min(a,b)<=1, each pair's negative angular linear term is covered by
    # beta/(a+b)+beta/2. For min(a,b)>=1 it is bounded using the cap kcap.
    linear_penalty = 10*max(li.BETA/2,2*li.THETA*kcap*(1+li.BETA))
    # C_i k_ij² <= (1+beta)*max(theta^-2,kcap²). The projection contracts.
    square_penalty = li.THETA/2*5*4**2*(1+li.BETA)*max(li.THETA**-2,kcap**2)
    core_penalty = sum(6*b+9/lam+lam/(2*d) for b,d,lam in zip(li.B,li.D,li.RATE))
    return ((OUTER_C-1)*cutoff-linear_penalty-square_penalty-core_penalty
            -5*max(li.FIELD))

def report():
    mat,norm = forms(dict(zip(MONOMIALS,HE_TRIAL)),dict(zip(MONOMIALS,HE_TRIAL)))
    assert norm>0 and mat/norm<U_HE
    cost = regional(4,2,0,B,B,Q(9,20),Q(73,40))
    assert U_HE+cost <= -D
    assert tail_bound() >= TARGET
    margin = 2*Q("-10.5")+2*Q("-7.71")+TARGET-BETA*U_HE
    assert margin == Q(24,125)
    result = dict(he4=dict(neutral_helium_trial=str(mat/norm), U=str(U_HE), b=str(B),d=str(D),
                           exterior_regional_cost=str(cost),rate=str(RATE),
                           exact_margin=str(margin),tail_lower=str(tail_bound()),
                           tail_cutoff="400",geometry_lower=str(TARGET)),
                  he3=he3_escape(),li_gaps=li_gaps())
    for r in (Q(".75"),Q(".78"),Q(".80"),Q(".85"),Q(".9"),Q(1)):
        val = li_simplex_upper(r)
        if val < li.GEOMETRY_TARGET:
            result["li5_rank_relaxation_counterexample"] = dict(rank=4, equiradius=str(r),
                off_diagonal="-1/4", exact_upper=str(val), decimal_upper=float(val),
                target=str(li.GEOMETRY_TARGET))
            break
    a,b=Q(".779"),Q(".991")
    val = li_orthogonal_upper(a,b)
    assert val<Q("37.49")
    restricted_upper = Q("37.49")+2*sum(LI_LEVEL_UPPER[0])+LI_LEVEL_UPPER[1][0]-li.BETA*li.U
    assert restricted_upper<0
    result["li5_orthogonal_rank_relaxation_counterexample"] = dict(
        rank=5,radii=[str(a)]*4+[str(b)],off_diagonal="0",exact_upper=str(val),
        decimal_upper=float(val),certified_coarse_upper="3749/100",
        rank_free_occupation_margin_upper=str(restricted_upper))
    far = li_far_tail(Q(4096))
    assert far>li.GEOMETRY_TARGET
    result["li5_analytic_tail"] = dict(cutoff="4096",exact_lower=str(far),
                                      decimal_lower=float(far),target=str(li.GEOMETRY_TARGET))
    return result


if __name__ == "__main__":
    print(json.dumps(report(),indent=2))
