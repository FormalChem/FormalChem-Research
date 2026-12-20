"""Scalar certificates for continuum lower endpoints. Analytic reductions are explicit
in the output, with the source dependencies separated from new arithmetic.
"""
import json
from pathlib import Path
from flint import arb, ctx, fmpq as Q
from certified_trials import interval

HERE = Path(__file__).resolve().parent
ctx.prec = 384


def pair(n, z, fraction, beta, c):
    # (r^2+s^2+beta)/d. Write p=r+s, v=4rs/p^2, t=cos, y=d/p,
    # v*t=2-2*y^2-v. After subtracting p*(a+b*v*t), multiply
    # the p-coefficient by y. It is
    # (y-Y)^2*(2*b*y+1/(2*Y^2))+(1-v)*(1/2-b*y)+C*y^2.
    # The diagonal of the PSD matrix 4rs*t/(r+s) is 2r. Thus the
    # off-diagonal sum over pairs is at least -sum r.
    homogeneous = Q(791*n-1427,1000)
    residual_z = (z-fraction*homogeneous)/(1-fraction)
    Y = arb(Q(n,2*(n-1))).sqrt()
    q = arb(residual_z)/(n-1)
    b = (1-q*Y)/(4*Y**3)
    a = q+b/(n-1)
    C = (arb(1)/2-q*Y)/Y**2
    if not (0 <= fraction < 1 and 0 < b <= arb(1)/2 and C > 0):
        raise ArithmeticError("pair minorant")
    # The remaining beta/p/y gives 2*sqrt(C*beta) by AM-GM. Apply
    # the homogeneous estimate to a fraction of the r^2+s^2 term only.
    total = n*(n-1)*arb(c)*(arb((1-fraction)*beta)*C).sqrt()
    return total, dict(N=n, Z=str(z), c=str(c), beta=str(beta),
                       homogeneous_fraction=str(fraction), homogeneous_coefficient=str(homogeneous),
                       residual_Z=str(residual_z), a=interval(a), b=interval(b),
                       Y=interval(Y), C=interval(C), pair_total_lower=interval(total))


def exterior():
    # At c=129/100 replace the exterior estimate for the second order
    # statistic. Localize only the innermost radius via sine and cosine.
    c = Q(129,100)
    a = Q(58489,100000)
    d = [0,0,Q(1,2),Q(173205,100000),Q(3674234,10**6),Q(6324555,10**6)]
    for i in range(2,6):
        if not d[i]**2*2*i <= Q(i*(i-1),2)**2*(i-1):
            raise ArithmeticError("spherical bound")
    ims = Q(355,113)**2/(8*(2-a)**2)
    costs = []
    for m,r,lam,sigma in ((5,a,Q(96340,100000),Q(156348,100000)),
                          (4,Q(2),Q(46197,100000),Q(192394,100000))):
        z = 3 if m == 5 else 3-c/2
        charge = z-lam*sigma**2
        fee = lam**2/2 + lam*(sigma-1)**2/r
        levels = [i*charge-c*d[i] for i in range(m+1)]
        loss = ims + (0 if m==5 else Q(9,2)) + m*fee + max(levels)/r
        if not loss < Q(6655,1000):
            raise ArithmeticError("outer lower bound")
        costs.append(dict(m=m,R=str(r),lam=str(lam),sigma=str(sigma),
                          Z_eff=str(z),fee=str(fee),scores=list(map(str,levels)),
                          total_cost=str(loss)))
    return dict(c=str(c), a=str(a), ims=str(ims), d=list(map(str,d)), costs=costs,
                support="second smallest radius >= 2",
                partition="theta=clip(pi*(r_min-a)/(2*(2-a)),0,pi/2). sin(theta) all outer, cos(theta) one inner split by unique index",
                one_inner="-9/2 by hydrogen. 1/d_inner,j >= 1/(2*r_j) for other four",
                kinetic="u=(r-R)*exp(-lam*r)/r, -Delta u/(2u)=lam/(r-R)-lam^2/2 >= lam*sigma^2/r-fee",
                potential="exterior minimum of -q*sum(1/r)+c*W at boundary or infinity by separate harmonicity. i on sphere gives >=(c*d_i-i*q)/R by Jensen on squared distances",
                second_exterior_floor="-1331/200")


def moments(n):
    if n == 4:
        beta, base, end = Q(4), Q(25)-21-2*Q(771,100), Q(4,3)
        initial, slope = Q(-29,10),Q(102,100)
        # Two-electron dilated minimizing sequence at Z=2: T=-E>=2.9,
        # B=2*A-2*T<=4*sqrt(T)-2*T by hydrogen, decreasing past T=1.
        if not (2*Q(29,10)+slope)**2 > 16*Q(29,10):
            raise ArithmeticError("He screening")
        rates = [(Q(3,10),Q(39,25),Q(-13,10),Q(-13,10))]
        paid = Q(2828,1000)
        source = ["he4_geometry_ge_25","he4S0_nonneg","he4S1_negIndex_le","he4P0_nonneg",
                  "real_he4_exterior_form_lower","real_he_22_upper"]
    else:
        beta, base, end = Q(5,2),Q(-57233,1000)+Q(77,2),Q(129,100)
        initial, slope = Q(-374851,50000),Q(269,100)
        rates = [(Q(2407,10000),Q(22189,6250),Q(-197339,50000),Q(-197339,50000)),
                 (Q(5161,10000),Q(126409,200000),Q(-1372995,200000),Q(-6655,1000))]
        paid = Q(2236,1000)
        source = ["Li5Removal.compact_total","real_li5_exterior_gap_one",
                  "real_li5_exterior_gap_two","real_li_anion_upper","scaled_second_exterior"]
    if not paid**2 < 2*beta:
        raise ArithmeticError("uniform pair payment")
    rows = []
    for c in (Q(1),end):
        u = initial+(c-1)*slope
        margin = base + Q(n*(n-1),2)*paid*(c-1)-beta*u
        corrections = []
        for lam,d,e0,e1 in rates:
            ext = e0+(e1-e0)*(c-1)/(end-1)
            gap = ext-u
            if gap <= 0:
                raise ArithmeticError("exterior separation")
            loss = max(Q(0),lam/2*(1/gap-1/d))
            margin -= loss
            corrections.append(dict(rate=str(lam),reference_gap=str(d),exterior=str(ext),
                                    gap=str(gap),loss=str(loss)))
        if not margin>0:
            raise ArithmeticError("scaled removal")
        rows.append(dict(c=str(c),scaled_energy_upper=str(u), corrections=corrections,
                         margin=str(margin)))
    return dict(N=n, reference_Z=n-2, beta=str(beta), base=str(base), sources=source,
                energy_at_one_upper=str(initial), pair_slope_upper=str(slope),
                weighted_pair_floor=str(paid), endpoints=rows)


def obstruction():
    # Place 6k+r points on the unit sphere. Octahedra contribute
    # 3 antipodal and 12 perpendicular pairs. Different blocks undergo
    # independent uniform rotations, giving E(1/d)=1 for every cross pair.
    # The mean of 2*W - (N-2)*N thus has negative slope in k.
    d6 = arb(27)/2-6*arb(2).sqrt()
    slope = 6-2*d6
    cases = []
    for r in range(6):
        at_one = slope+r-r//2
        if not (slope < 0 and at_one < 0):
            raise ArithmeticError("angular obstruction")
        cases.append(dict(r=r,antipodal_pairs=r//2,upper_at_k_one=interval(at_one)))
    return dict(Z="all integers >=4",N="Z+2=6*k+r, k>=1, 0<=r<6",
                scope="pointwise lower bounds for P_beta-Z*sum r_i with only a bounded one-body screen",
                unit_sphere="k octahedra, floor(r/2) antipodal pairs, r mod 2 singletons, independent uniform rotations",
                cross_pair_mean="integral_{-1}^1 (2-2t)^(-1/2) dt/2 = 1",
                octahedron_deficit="15-(3/2+12/sqrt(2))", pair_deficit="1/2",
                W="sum_{i<j}1/d_ij on the unit sphere",
                mean_coefficient="E[2W-Z*N]=(12*sqrt(2)-21)*k+r-floor(r/2)",
                slope=interval(slope), cases=cases,
                scaled="some collision-free configuration has 2W-Z*N<0. Scaling by R gives R*(2W-Z*N)+beta*W/R -> -infinity",
                atomic_binding_inference=None)


def run():
    data = json.loads((HERE/"continuum_trials.json").read_text())
    _,e,d = data["2"]["H_minus_Ha"]
    if not (Q(e,d) < Q(-52774,100000) and Q(data["4"]["B_pair"]) < Q(269,100)):
        raise ArithmeticError("trial input")
    # N=3. q_beta >= beta*h_Z - 3/8 by completing the square for
    # r*grad+3/2. Sum the hydrogen eigenvalues with multiplicity two.
    z = Q(51,50)
    beta = Q(181,100)
    g, three = pair(3,z,Q(0),beta,Q(1))
    margin = g-arb(Q(9,8)+beta*z*z*(Q(9,8)-Q(52774,100000)))
    if not margin > 0:
        raise ArithmeticError("three")
    three.update(margin=interval(margin),range_Z=["1","51/50"],
                 method="Hardy cost 3N/8, hydrogen fill -9Z^2/8, E2<=-0.52774*Z^2 by dilation, worst endpoint Z=51/50")
    # For c >= 1.29 the same one-particle bounds used for N >= 6 apply
    # to N=5. The surplus pair weight at beta=1/2 is >=1 per pair.
    c0 = Q(129,100)
    h = Q(791*5-1427,1000)
    g5 = Q(82,100)
    if g5**2 > (c0*h-3)*c0*2:
        raise ArithmeticError("homogeneous geometry")
    a = 3-Q(5,16)*c0
    rows = []
    for c in (c0,Q(3,2)):
        u = a*a-6*a+c*Q(5,8)*a
        margin = 5*g5+10*(c-c0)-5-3*Q(4,5)-u/2
        if not margin > 0:
            raise ArithmeticError("five")
        rows.append(dict(c=str(c),U_1s2=str(u),margin=str(margin)))
    five = dict(N=5,g=str(g5),homogeneous=str(h),trial_exponent=str(a),endpoints=rows,
                pair_lower="5*sqrt((c0*h-3)*c0*2)+10*(c-c0), Cauchy sum(1/d)>=25/sum r")
    # N=6. In fixed Z0=3 units, the scaled electron repulsion c runs
    # from 24/25 to 6/5. Pair term increases at least 15 per unit.
    c0 = Q(24,25)
    g, six = pair(6,3/c0,Q(93,100),Q(1,2),c0)
    margins = []
    for c in [c0,Q(1),Q(6,5)]:
        u = Q(-374851,50000)+max(Q(0),c-1)*Q(269,100)
        m = g+arb(15*(c-c0)-5-4*Q(4,5)-u/2)
        if not m > 0:
            raise ArithmeticError("six")
        margins.append(dict(c=str(c),U=str(u),margin=interval(m)))
    six["endpoints"] = margins
    return dict(status="positive_exact_scalar_margins", Lean_recheck="not_run",
                scope="analytic reductions use existing form estimates. New real-Z arguments are not formalized",
                bounds={"3":"51/50","4":"2","5":"3","6":"25/8"},
                reductions=dict(
                    dilation="r_physical=c*r, c=Z0/Z. c^2*H=T-Z0*A+c*W, W=sum 1/d_ij",
                    implication="strict binding gives exponentially decaying eigenstate by HVZ and Agmon. Pair H-E with each r_i^2 and use H_without_i>=E. Add beta*(H-E)",
                    necessary="0 >= <sum q_beta + c*P_beta - Z0*sum r> - beta*U, E_scaled<=U",
                    q_beta="(r^2+beta)|grad|^2/2-3/2-beta*Z0/r",
                    P_beta="sum_{i<j}(r_i^2+r_j^2+beta)/d_ij >= binom(N,2)*sqrt(2*beta)",
                    moments="order statistic rho, exterior lower L on rho>=b. IMS multiplier (rho-b)_+ gives <(rho-b)_+^2> <= Pr(rho>=b)/(2*(L-U))",
                    margin="base+binom(N,2)*(c-1)*pair_floor-beta*U-sum rate*max(0,1/(L-U)-1/d)/2",
                    extension="exterior floors interpolate by form linearity, margins concave on each indicated c interval, endpoints suffice",
                    Pauli="Z0=3,beta=1/2: sum q >= -5-(N-2)*4/5 via liGe6_S0_nonneg, liGe6_S1_negIndex_le, liGe6_P0_nonneg",
                    homogeneous="SecondPeriod.HomogeneousFamily.homogeneous_bound",
                    pair_identity="p=r+s,v=4rs/p^2,t=cos(theta),y=d/p. 1-v/2-y*(a+b*v*t)=(y-Y)^2*(2*b*y+1/(2*Y^2))+(1-v)*(1/2-b*y)+C*y^2",
                    pair_sum="p*v*t=4*x_i.x_j/(r+s) PSD by Laplace integral. diagonal 2r. (N-1)*a-b=residual_Z. AM-GM on remaining p*C*y and beta/(p*y)",
                    small_Z="Lieb N<2Z+1 excludes Z<=(N-1)/2"),
                constant_screen_obstruction=obstruction(),
                three=three, four=moments(4), scaled_second_exterior=exterior(),
                five_near_three=moments(5), five_low_charge=five, six=six)


if __name__=="__main__":
    out = run()
    (HERE/"nonbinding.json").write_text(json.dumps(out,indent=2)+"\n")
    print(out["status"],out["bounds"])
