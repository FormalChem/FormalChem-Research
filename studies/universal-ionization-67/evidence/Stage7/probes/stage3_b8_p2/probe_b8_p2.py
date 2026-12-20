"""Boron weighted-removal comparison with one or two exterior moments."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, floor, isqrt, pi
from pathlib import Path
import json
import resource
import sys
import time

import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.optimize import minimize

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / "be_dianion_breakthrough"))
from geometry import certify
from low_z import CERTIFICATES, numeric_spectrum, sqrt_floor
from one_moment import cross_certificate
from radial import count, finite_difference
from slater import PARAMETERS, energy

Z, N = 5, 8
PAIRS = comb(N, 2)
PI_UPPER = Q(355,113)


def qround(x, scale=10**6):
    return Q(round(float(x)*scale), scale)


def sqrt_upper(value):
    scale = 10**9
    return Q(isqrt(value.numerator * scale**2 // value.denominator) + 1, scale)


def optimized_trial():
    baseline = list(map(Q, PARAMETERS[Z]))
    proposal = minimize(lambda x: float(energy(Z, *(qround(v) for v in x))),
                        np.array(baseline, dtype=float), method="Nelder-Mead",
                        options={"xatol": 2e-5, "fatol": 1e-10})
    exponents = [qround(x) for x in proposal.x]
    return energy(Z, *baseline), energy(Z, *exponents), exponents


def angular_rows():
    rows = []
    for k, source in ((0, 8), (1, 7), (2, 7)):
        item = CERTIFICATES[str(source)]
        coefficients = {(p, l): c for p, l, c in item["coefficients"]}
        proof = certify(coefficients)
        den = item["denominator"]
        if proof is None or den != 10**6 or min(coefficients.values()) < 0:
            raise ArithmeticError("unverified angular polynomial")
        particles = N-k
        gamma = Q((particles-1)*coefficients[0,0]
                  - sum(c for key,c in coefficients.items() if key!=(0,0)), den)
        delta = gamma+k-Z
        dipole = Q(coefficients.get((1,1),0),den)
        cost = Z+delta+Q(k,16)/dipole if k else Q(0)
        rows.append(dict(k=k, gamma=gamma, slope=delta, cost=cost, dipole=dipole,
                         numerator_coefficients=item["coefficients"], denominator=den,
                         bernstein=proof))
    return rows


def p2_coulomb_constant():
    # With s_ij=r_i+r_j, A_ij=r_i*r_j/s_ij and B_ij=(r_i*r_j)^2/s_ij^3:
    # sum d_ij <= (N-1+1/3)S-sum A_ij-(2/3)sum B_ij. The 1/3
    # comes from the diagonal costs of PSD A+B for P1 and B/3 for P2.
    cutoff = Q(13,50)
    a = (1-cutoff)/(4*cutoff)
    b = a*a/(N-1)
    balanced = PAIRS**2/(N-1+Q(1,3)-a-Q(2,3)*b)
    m = N-1
    # Triangle and Jensen separately on the pairs excluding/involving r_max.
    # The function below is increasing in r_max/S >= 1/N.
    unbalanced = Q(comb(m,2)**2,m-1)/(1-cutoff) + Q(m*m)/(1+(m-1)*cutoff)
    return min(balanced,unbalanced), dict(max_radius_split=cutoff,
                                          balanced_constant=balanced,
                                          unbalanced_constant=unbalanced,
                                          triangle_constant=Q(N*N*(N-1),4))


@lru_cache(None)
def exterior_numeric(n, k, cutoff, cap, options):
    best = None
    for scale, tangent in options:
        setting = (k, cap, Q(0), scale, tangent)
        size = 1200
        h = (55-float(cutoff))/(size+1)
        radii = float(cutoff)+h*np.arange(1,size+1)
        dimless = float(scale)/(radii+float(scale))
        direct = (-Z/radii+k/(radii+float(cap))+
                  (float(tangent)*dimless-dimless**2/2)/float(scale))
        off = np.full(size-1,-1/(2*h*h))
        eigs = []
        for ell in range(2):
            radial = eigh_tridiagonal(1/(h*h)+direct+ell*(ell+1)/(2*radii**2),off,
                                      select="i",select_range=(0,3),eigvals_only=True)
            eigs.extend(e for e in radial for _ in range(2*(2*ell+1)))
        value = sum(sorted(eigs + [0.]*n)[:n]) - float(tangent*tangent/(2*scale))
        if best is None or value > best[0]:
            best = value, setting
    return best


@lru_cache(None)
def counts_lower(n, beta, start, setting, subdivisions):
    # Only l=0,1 are needed to fill eight: two 1s plus six 1p slots.
    # All l>=2 and all radial p excitations lie above the first p threshold.
    all_rows = []
    candidates = []
    for ell, levels in ((0,n//2),(1,1)):
        guesses = finite_difference(Z, None if beta is None else float(beta), ell,
                                    start=float(start), n=4700, levels=levels, screening=setting)
        entries = []
        for j, estimate in enumerate(guesses):
            threshold = Q(min(floor(estimate*1000)-1, -41 if beta is None else -376),1000)
            step = Q(1,1000)
            while count(Z,beta,ell,threshold,lower=True,start=start,
                        subdivisions=subdivisions,screening=setting)>j:
                threshold -= step
                step *= 2
            entries.append(threshold)
            candidates.extend([threshold]*(2*(2*ell+1)))
        # A finite-difference search can return fewer levels than requested,
        # including zero for weighted p. Bound every omitted radial state.
        remaining = entries[-1] if len(entries)==levels else Q(-1,100) if beta is None else Q(-19,50)
        if len(entries)<levels:
            while count(Z,beta,ell,remaining,lower=True,start=start,
                        subdivisions=subdivisions,screening=setting)>len(entries):
                remaining -= Q(1,1000)
        all_rows.append(dict(ell=ell,levels=entries,remaining_lower=remaining))
        candidates.extend([remaining]*n)
    # Monotonicity in l puts all l>=2 above the l=1 ground floor.
    p = all_rows[1]
    candidates.extend([p["levels"][0] if p["levels"] else p["remaining_lower"]]*n)
    return sum(sorted(candidates)[:n]), all_rows


def exterior_exact(n, cutoff, setting, subdivisions=256):
    value, spectra = counts_lower(n, None, cutoff, setting, subdivisions)
    _, _, _, scale, tangent = setting
    return dict(cutoff=cutoff, screening=setting, one_body_floors=spectra,
                raw_energy_lower=value-tangent*tangent/(2*scale))


def moment_choices(upper):
    options1 = {}
    options2 = []
    starts = tuple(map(Q, (".12",".16",".18",".20",".22",".24",".27",".30",
                           ".34",".38",".42",".48",".55",".65",".8","1")))
    for a in starts:
        options = tuple(product({a, 2*a, 4*a, Q(1)}, map(Q,("2","2.5","2.75","3","3.25","3.5"))))
        options1[a] = exterior_numeric(N, 0, a, a, options)
    for b in map(Q,(".65",".8","1","1.2","1.5","1.8","2.2","2.6")):
        options = tuple(product({b/2,b,2*b,Q(1)}, map(Q,("2","2.5","3","3.5"))))
        out, setting = exterior_numeric(N-1, 1, b, b, options)
        best = None
        for a,(empty,empty_setting) in options1.items():
            if a >= b:
                continue
            ims = (pi/(b-a))**2/8
            d = min(empty, -Z*Z/2+out)-ims-float(upper)
            if best is None or d > best[0]:
                best = (d,b,a,empty_setting,setting)
        if best[0] > 0:
            options2.append(best)
    return [(val-float(upper),a,s) for a,(val,s) in options1.items() if val>float(upper)], options2


def coefficients(rows, w, eta, nu):
    slope = sum(row["slope"]*factor for row,factor in zip(rows,w,strict=True))-eta
    one = sum(row["cost"]*factor for row,factor in zip(rows[1:],w[1:],strict=True))-eta-nu
    two = rows[2]["cost"]*w[2]-7*eta+nu if len(rows)==3 else 0
    return slope,[one,two][:len(rows)-1]


def dual_numeric(rows, cutoffs, gaps, pair_floor):
    order = len(cutoffs)
    effective = [float(b)+1/np.sqrt(2*d) for b,d in zip(cutoffs,gaps,strict=True)]
    rows = [{key:float(row[key]) for key in ("cost","slope")} for row in rows]

    def score(x):
        w = [1-sum(x[:order]),*x[:order]]
        eta,nu = x[order],x[order+1] if order==2 else 0
        slope, costs = coefficients(rows,w,eta,nu)
        slope_pos = max(slope,0)
        return 2*np.sqrt(slope_pos*pair_floor)-sum(max(c,0)*a for c,a in zip(costs,effective,strict=True))

    x0 = [0.9,0.025] if order==1 else [0.55,0.4,0.01,0.05]
    constraints = [{"type":"ineq","fun":lambda x:1-sum(x[:order])},
                   {"type":"ineq","fun":lambda x:sum(rows[i]["slope"]*v
                       for i,v in enumerate([1-sum(x[:order]),*x[:order]]))-x[order]}]
    result = minimize(lambda x:-score(x), x0, method="SLSQP", bounds=[(0,1)]*len(x0),
                      constraints=constraints, options={"ftol":5e-9,"maxiter":55})
    return score(result.x),result.x


def exact_dual(rows, b, d, beta, pair_constant, proposal):
    order = len(b)
    w1 = min(Q(1), max(Q(0),qround(proposal[0])))
    w2 = min(1-w1,max(Q(0),qround(proposal[1]))) if order==2 else Q(0)
    weights = [1-w1-w2,w1,w2][:order+1]
    eta = min(max(Q(0),qround(proposal[order])),
              max(Q(0),sum(row["slope"]*w for row,w in zip(rows,weights,strict=True))))
    nu = max(Q(0),qround(proposal[-1])) if order==2 else Q(0)
    slope,costs = coefficients(rows,weights,eta,nu)
    if slope < 0:
        raise ArithmeticError("negative radial-sum slope")
    lambdas = [max(Q(0),qround(float(max(c,0))/np.sqrt(2*float(gap))))
               for c,gap in zip(costs,d,strict=True)]
    result = 2*sqrt_floor(slope*beta*pair_constant)
    for c,cut,gap,multiplier in zip(costs,b,d,lambdas,strict=True):
        if c>0:
            if multiplier <= 0:
                raise ArithmeticError("missing moment multiplier")
            result -= c*cut+c*c/(4*multiplier*gap)
        result -= multiplier/2
    return dict(geometry_lower=result, convex_weights=weights, sum_constraint_dual=eta,
                order_constraint_dual=nu, moment_multipliers=lambdas, radial_sum_slope=slope)


def relaxed_witness(rows,b,d,beta,pair_constant,dual):
    order = len(b)
    lam = dual["moment_multipliers"]
    slopes = [float(row["slope"]) for row in rows]
    costs = [float(row["cost"]) for row in rows]
    bs,ds,ls = [np.array(item,dtype=float) for item in (b,d,lam)]

    def envelope(x):
        rsum, *first = x
        first = np.array(first)
        return (max(slopes[k]*rsum-costs[k]*sum(first[:k]) for k in range(order+1))
                +float(beta*pair_constant)/rsum+sum(ls*(ds*np.maximum(0,first-bs)**2-.5)))

    def feasible(x):
        return x[0]-8*x[1] if order==1 else min(x[0]-x[1]-7*x[2],x[2]-x[1])

    guess = [12.,*bs]
    result = minimize(envelope,guess,method="SLSQP",bounds=[(1e-4,200)]+[(0,40)]*order,
                      constraints=[{"type":"ineq","fun":feasible}],
                      options={"maxiter":350,"ftol":1e-12})
    s = qround(result.x[0])
    first = sorted(qround(r) for r in result.x[1:])
    s = max(s,8*first[0] if order==1 else first[0]+7*first[1])
    branches = [row["slope"]*s-row["cost"]*sum(first[:k]) for k,row in enumerate(rows)]
    value = max(branches)+beta*pair_constant/s
    value += sum(m*(gap*max(Q(0),r-cut)**2-Q(1,2))
                 for m,gap,r,cut in zip(lam,d,first,b,strict=True))
    remaining = (s-sum(first))/(N-order)
    return dict(geometry_upper_at_relaxation_witness=value, radial_sum=s,
                lifted_moment_radii=first, ordered_radii_with_equal_untracked_tail=[*first,*([remaining]*(N-order))],
                affine_branch_values=branches)


def optimize_numeric(rows, first, second, upper, p2):
    betas = tuple(map(Q,(".18",".25",".32",".38",".44",".5",".6",".72",".9")))
    orbital = {beta:numeric_spectrum(Z,float(beta),N,max_ell=1)-float(beta*upper) for beta in betas}
    results = {}
    for order,coulomb in ((1,Q(112)),(1,p2),(2,p2)):
        proposals = []
        for item1 in first:
            for item2 in second if order==2 else [None]:
                gaps=[item1[0]]
                cuts=[item1[1]]
                if item2:
                    gaps.append(item2[0])
                    cuts.append(item2[1])
                for beta in betas:
                    geom,_ = dual_numeric(rows[:order+1],cuts,gaps,float(beta*coulomb))
                    proposals.append((geom+orbital[beta],beta,item1,item2,coulomb))
        results[(order,coulomb)] = sorted(proposals,key=lambda item:item[0],reverse=True)
        print("B numeric best", order, float(coulomb), len(proposals), results[(order,coulomb)][0][:2], flush=True)
    return results


def encode(value):
    if isinstance(value,Q):
        return str(value)
    raise TypeError(type(value))


def verified_rows(rows, numeric, upper):
    results = []
    for (order,pair_constant), attempts in numeric.items():
        options = []
        # Keep distinct (beta,b1) proposals among the two-moment settings,
        # whose numerical scores can tie when the second multiplier is zero.
        shortlist = []
        for candidate in attempts:
            key = (candidate[1],candidate[2][1])
            if order==1 or all((row[1],row[2][1])!=key for row in shortlist):
                shortlist.append(candidate)
            if len(shortlist)==4:
                break
        for estimate,beta,first,second,_ in shortlist:
            first_gap,cut,setting = first
            evidence = [exterior_exact(N,cut,setting)]
            b = [cut]
            d = [evidence[0]["raw_energy_lower"]-upper]
            if order==2:
                second_gap, b2, a2, empty_setting, filled_setting = second
                empty = exterior_exact(N,a2,empty_setting)
                filled = exterior_exact(N-1,b2,filled_setting)
                penalty = PI_UPPER**2/(8*(b2-a2)**2)
                filled_raw = filled["raw_energy_lower"]-Q(Z*Z,2)
                d.append(min(empty["raw_energy_lower"],filled_raw)-penalty-upper)
                b.append(b2)
                evidence.append(dict(split_a=a2,b=b2,penalty_upper=penalty,
                                     all_exterior=empty,one_inner_exterior=filled,
                                     one_inner_sector_lower=filled_raw))
            if min(d)<=0:
                continue
            d=[Q(floor(v*10**7),10**7) for v in d]
            _,opt = dual_numeric(rows[:order+1],b,list(map(float,d)),float(beta*pair_constant))
            dual = exact_dual(rows[:order+1],b,d,beta,pair_constant,opt)
            orbital,spectra = counts_lower(N,beta,Q(0),None,256)
            margin = orbital+dual["geometry_lower"]-beta*upper
            witness = relaxed_witness(rows[:order+1],b,d,beta,pair_constant,dual)
            two_active = None
            if order==2:
                forced = dict(dual,moment_multipliers=[dual["moment_multipliers"][0],
                                                       max(Q(1,20),dual["moment_multipliers"][1])])
                _,costs = coefficients(rows,forced["convex_weights"],forced["sum_constraint_dual"],
                                       forced["order_constraint_dual"])
                bound = 2*sqrt_floor(forced["radial_sum_slope"]*beta*pair_constant)
                for cost,cut,gap,rate in zip(costs,b,d,forced["moment_multipliers"],strict=True):
                    if cost>0:
                        bound -= cost*cut+cost*cost/(4*rate*gap)
                    bound -= rate/2
                two_active = dict(moment_multipliers=forced["moment_multipliers"],
                                  exact_margin_lower=orbital+bound-beta*upper,
                                  margin_lower_float=float(orbital+bound-beta*upper),
                                  relaxed_limiting_configuration=relaxed_witness(rows,b,d,beta,pair_constant,forced))
            if witness["geometry_upper_at_relaxation_witness"] < dual["geometry_lower"]:
                raise ArithmeticError("relaxation interval reversed")
            options.append(dict(status="passed" if margin>0 else "failed",order=order,
                                pair_constant=pair_constant,beta=beta,cutoffs=b,gaps_lower=d,
                                exterior_evidence=evidence,orbital_sum_lower=orbital,
                                orbital_sturm_floors=spectra,active_two_moment_comparison=two_active,**dual,
                                relaxed_limiting_configuration=witness,
                                exact_margin_lower=margin,margin_lower_float=float(margin),
                                numeric_proposal_margin=estimate))
        if not options:
            raise ArithmeticError("no positive exterior gap verified")
        winner = max(options,key=lambda item:item["exact_margin_lower"])
        results.append(dict(**winner, searched_parameter_rows=len(attempts),
                            rationally_replayed_rows=len(options),
                            rational_replay_margins=[item["exact_margin_lower"] for item in options]))
        print("B exact",order,float(pair_constant),winner["margin_lower_float"],
              "radii",winner["relaxed_limiting_configuration"]["ordered_radii_with_equal_untracked_tail"],flush=True)
    return results


def actual_angular_witness(row,upper):
    beta = row["beta"]
    b,d,lam = [np.asarray(row[key],dtype=float) for key in ("cutoffs","gaps_lower","moment_multipliers")]
    i,j = np.triu_indices(N,1)
    rng = np.random.default_rng(20261213)

    def objective(x):
        x = x.reshape(N,3)
        radii2 = np.sum(x*x,axis=1)
        r = np.sqrt(np.maximum(radii2,1e-24))
        diff = x[i]-x[j]
        inv = 1/np.maximum(np.linalg.norm(diff,axis=1),1e-12)
        weights = radii2[i]+radii2[j]+float(beta)
        order = np.argsort(r)[:len(b)]
        active = np.maximum(r[order]-b,0)
        value = weights@inv-Z*r.sum()+np.sum(lam*(d*active**2-.5))
        radial = np.full(N,-Z,dtype=float)
        radial[order] += 2*lam*d*active
        gradient = (radial/r)[:,None]*x
        angular = (weights*inv**3)[:,None]*diff
        np.add.at(gradient,i,2*inv[:,None]*x[i]-angular)
        np.add.at(gradient,j,2*inv[:,None]*x[j]+angular)
        return value,gradient.ravel()

    samples = []
    for step in range(20):
        axis = rng.normal(size=(N,3))
        axis /= np.linalg.norm(axis,axis=1)[:,None]
        distribution = np.array(row["relaxed_limiting_configuration"]["ordered_radii_with_equal_untracked_tail"],float)
        if step%3==1:
            distribution = rng.uniform(.1,4,size=N)
        elif step%3==2:
            distribution = np.full(N,rng.uniform(.5,3))
        fit = minimize(objective,(axis*distribution[:,None]).ravel(),jac=True,method="L-BFGS-B",
                       bounds=[(-40,40)]*(3*N),options={"maxiter":400,"ftol":1e-11})
        samples.append((fit.fun,fit.x))
    _,point = min(samples,key=lambda item:item[0])
    positions = [[qround(v,10**8) for v in x] for x in point.reshape(N,3)]
    r2 = [sum(v*v for v in x) for x in positions]
    r_lo = sorted(sqrt_floor(v) for v in r2)
    r_hi = sorted(sqrt_upper(v) for v in r2)
    lo,hi = -Z*sum(r_hi),-Z*sum(r_lo)
    for x,y in zip(i,j,strict=True):
        dist2 = sum((u-v)**2 for u,v in zip(positions[x],positions[y],strict=True))
        lo += (r2[x]+r2[y]+beta)/sqrt_upper(dist2)
        hi += (r2[x]+r2[y]+beta)/sqrt_floor(dist2)
    for endpoint, radii in ((0,r_lo),(1,r_hi)):
        value = sum(rate*(gap*max(Q(0),r-cut)**2-Q(1,2))
                    for rate,gap,r,cut in zip(row["moment_multipliers"],row["gaps_lower"],radii[:len(b)],row["cutoffs"],strict=True))
        if endpoint==0:
            lo += value
        else:
            hi += value
    return dict(cartesian_positions=positions,sorted_radii_lower=r_lo,sorted_radii_upper=r_hi,
                candidate_geometry_interval=[lo,hi],candidate_geometry_interval_float=[float(lo),float(hi)],
                candidate_margin_using_orbital_floor_interval_float=[
                    float(row["orbital_sum_lower"]+v-beta*upper) for v in (lo,hi)],
                floating_local_search_starts=len(samples))


def main():
    start = time.monotonic()
    baseline,upper,exponents = optimized_trial()
    rows = angular_rows()
    pair_floor,p2_proof = p2_coulomb_constant()
    cross = cross_certificate()
    first,second = moment_choices(upper)
    print("B exterior choices",len(first),len(second),"optimized trial",float(upper),flush=True)
    checked = verified_rows(rows,optimize_numeric(rows,first,second,upper,pair_floor),upper)
    best = max(checked[1:],key=lambda item:item["exact_margin_lower"])
    out = dict(Z=Z,N=N,status=best["status"],neutral_trial={"configuration":"1s^2 2s^2 2p",
                "baseline":baseline,"optimized_exponents":exponents,"exact_upper":upper,"upper_Ha":float(upper)},
               exact_best_P2_margin_lower=best["exact_margin_lower"],
               best_P2_margin_lower_float=best["margin_lower_float"],best_P2_moment_order=best["order"],
               limiting_configuration=best["relaxed_limiting_configuration"],
               angular_candidate=actual_angular_witness(best,upper),
               geometry_scope="global lower from max of affine pinned branches; the reported limiting radii minimize the relaxation to the reported enclosure precision",
               continuum_implication="A positive margin would exclude E(5,8) eigenstates at or below E(5,7) by weighted removal and the exterior-gap moments",
               P2_positivity="P2(u·v)=(3/2) tr[(uu^T-I/3)(vv^T-I/3)] in three dimensions. A and B are PSD Laplace kernels; apply Schur products to P1 and P2.",
               angular_pinning="For k pinned inner radii, complete 2*d*||F_outer||²+<F_inner,F_outer>, with F=sum r*exp(-r*t)*u. The loss is <= k*S_inner/(16*d).",
               angular_rows=rows,cross_bernstein_leaves=cross,P2_distance_polytope=p2_proof,
               numerical_first_gap_options=[[d,b,s] for d,b,s in first],
               numerical_second_gap_options=[[d,b,a,e,f] for d,b,a,e,f in second],
               comparisons=checked,
               global_optimum_not_run="Exhaustive domain certification of full eight-radii/three-dimensional geometry or of the continuous parameter optimum",
               seconds=time.monotonic()-start,peak_RSS_KiB=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
    (ROOT/"results.json").write_text(json.dumps(out,default=encode,indent=2,allow_nan=False)+"\n")
    print("B seconds/RSS KiB",out["seconds"],out["peak_RSS_KiB"],flush=True)


if __name__=="__main__":
    main()
