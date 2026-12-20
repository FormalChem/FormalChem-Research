"""Thresholds of two radial models, with exact polynomial residuals and Arb signs."""
import json
from pathlib import Path
from flint import arb, arb_mat, ctx, fmpq as Q

ctx.prec = 2048


def bracket(lo, hi, digits):
    scale = 10**digits
    a = int((lo*scale).floor())
    b = int((hi*scale).ceil())
    return dict(lower_numerator=a, upper_numerator=b, denominator=scale,
                width_numerator=b-a, midpoint_approx=(a+b)/(2*scale))


def inner(a, b):
    return sum(x*y/Q(i+j+1) for i, x in enumerate(a) if x
               for j, y in enumerate(b) if y)


def polar(R, l, degree=80):
    # t=R/r, f=t*u(R/t). 2R times the radial form equals
    # int_0^1 (|f'|^2 + (2R/t^3 + L/t^2 - alpha/R^2)|f|^2) dt.
    # Form closure from compact supports gives the sharp sign criterion.
    # The first eigenfunction at equality decays exponentially in 1/sqrt(t).
    L = l*(l+1)
    n = degree+1
    # Ritz functions b_i=t^(i+3)(1-t). Inverse iteration only proposes
    # coefficients. All decisions below are made again over the rationals.
    def moment(p):
        return Q(2, (p+1)*(p+2)*(p+3))

    def stiffness(i, j):
        a, b = i+3, j+3
        p = a+b
        return (Q(a*b, p-1) - Q(2*a*b+p, p) + Q((a+1)*(b+1), p+1)
                + 2*R*moment(p-3) + L*moment(p-2))

    mass = arb_mat([[arb(moment(i+j+6)) for j in range(n)] for i in range(n)])
    h = arb_mat([[arb(stiffness(i,j)) for j in range(n)] for i in range(n)])
    it = h.solve(mass)
    v = arb_mat([[int(i == 0)] for i in range(n)])
    for _ in range(135):
        v = it*v
        v = arb_mat([[v[i,0].mid()] for i in range(n)])
    scale = (arb(10)**130)/max(abs(v[i,0]) for i in range(n))
    c = [int((v[i,0]*scale).mid().floor().unique_fmpz()) for i in range(n)]
    f = [0]*(n+4)
    for i, x in enumerate(c):
        f[i+3] += x
        f[i+4] -= x
    hf = [0]*len(f)
    for i in range(3, len(f)):
        hf[i-2] += (L-i*(i-1))*f[i]
        hf[i-3] += 2*R*f[i]
    norm = inner(f, f)
    mu = inner(f, hf)/norm
    variance = inner(hf, hf)/norm-mu**2
    # Neumann split at a. Lower bounds for the first left and second
    # right eigenvalues, using pi > 3.14 and Dirichlet at 0 and 1.
    def separator(a):
        c0 = Q(314,100)**2/4
        return min(2*R/a**3+(L+c0)/a**2, 2*R+L+9*c0/(1-a)**2)
    sep, cut = max((separator(Q(i,100)), i) for i in range(1, 100))
    if not (norm > 0 and variance >= 0 and mu < sep):
        raise ArithmeticError("Temple separator")
    low = mu - variance/(sep-mu)
    return dict(ell=l, alpha_critical_bohr3=bracket(R**2*low, R**2*mu, 18),
                neumann_split=f"{cut}/100", lambda2_lower=str(sep),
                variance=float(arb(variance)), coefficients=c)


def square_well(R):
    # u=sqrt(r) K_1(sqrt(8r)) in the zero-energy exterior. Match the
    # logarithmic derivative of sin(x r/R) across R in its nodeless branch.
    t = arb(8*R).sqrt()
    exterior = -(t/2)*t.bessel_k(0)/t.bessel_k(1)
    lo, hi = Q(8,5), Q(314,100)

    def mismatch(x):
        return arb(x)*arb(x).cot()-exterior

    if not (arb.pi()/2 < arb(lo) and arb(hi) < arb.pi()
            and mismatch(lo) > 0 and mismatch(hi) < 0):
        raise ArithmeticError("root branch")
    for _ in range(145):
        x = (lo+hi)/2
        y = mismatch(x)
        if y > 0:
            lo = x
        elif y < 0:
            hi = x
        else:
            raise ArithmeticError("indeterminate Arb sign")
    return dict(depth_critical_Ha=bracket(lo**2/(2*R**2), hi**2/(2*R**2), 30),
                x_left=str(lo), x_right=str(hi))


if __name__ == "__main__":
    rows = []
    for R in (1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 20):
        item = dict(R_bohr=R, necessary_alpha_gt_bohr3=2*R**3,
                    hard_wall=[polar(R, l) for l in range(3)], square_well_s=square_well(R))
        rows.append(item)
        print(R, [x["alpha_critical_bohr3"]["width_numerator"] for x in item["hard_wall"]],
              item["hard_wall"][0]["alpha_critical_bohr3"]["midpoint_approx"], flush=True)
    save = dict(scope="one_channel_radial_models_only", units="Hartree atomic",
                alpha_D="positive scalar dipole polarizability",
                tail="V=1/r-alpha_D/(2*r^4)", s_wave_peak_r="(2*alpha_D)^(1/3)",
                s_wave_peak_height="3/(4*r_peak) if r_peak>=R",
                s_wave_zero="(alpha_D/2)^(1/3)",
                hard_wall=dict(domain="u(R)=0, r>R", potential="tail + ell*(ell+1)/(2*r^2)",
                    criterion="negative eigenvalue iff alpha_D>R^2*lambda_1",
                    lambda_1="min Rayleigh(-d^2/dt^2+2R/t^3+ell*(ell+1)/t^2), H0^1(0,1) with finite potential integral",
                    transform="t=R/r, f=t*u(R/t)", polynomial="t^3*(1-t)*sum_i coefficients[i]*t^i",
                    enclosure="Temple <= lambda_1 <= Rayleigh, exact rational polynomial moments",
                    lambda2="Neumann split at a, min(2R/a^3+(L+pi^2/4)/a^2,2R+L+9pi^2/(4(1-a)^2)), L=ell(ell+1), pi>3.14"),
                square_well_s=dict(domain="u(0)=0", potential="r<R: -depth, r>=R: 1/r",
                    criterion="negative eigenvalue iff depth>x^2/(2R^2)",
                    root="x*cot(x)=-sqrt(2R)*K0(sqrt(8R))/K1(sqrt(8R)), pi/2<x<pi",
                    exterior="sqrt(r)*K1(sqrt(8r))", enclosure="Arb monotone sign bisection"),
                equality="zero energy, no strict binding", arb_bits=ctx.prec,
                resonance_poles="not_run", physical_alpha_D=None, physical_binding_inference=None,
                omitted=["core penetration in wall model", "exchange", "channel coupling",
                         "permanent multipoles", "anisotropy", "higher response"],
                rows=rows)
    Path(__file__).with_name("barrier_diagnostics.json").write_text(json.dumps(save, indent=2)+"\n")
