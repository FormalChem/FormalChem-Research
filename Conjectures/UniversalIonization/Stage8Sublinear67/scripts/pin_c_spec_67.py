"""Exact scalar certificate for spin two, kinetic -Delta/2 and D including 1/2.

The continuum comparison is split into explicit hypotheses in Lean. This file
computes their budgets, including the cost of the change of radial variable.
Run with python3 -B scripts/pin_c_spec_67.py from Stage8Sublinear67.
"""
from fractions import Fraction as F
from math import factorial, isqrt
from pathlib import Path
import json


def ceil(x, scale=10000):
    return F(-(-x * scale // 1), scale)


def root(x, scale=10**8):
    k = isqrt(x * scale**2 // 1)
    upper = F(k + 1, scale)
    assert 0 <= F(k, scale)**2 <= x < upper**2
    return upper


def atan_interval(n):
    # Alternating even number of terms, then add the first omitted term.
    lo = sum(F((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(12))
    return lo, lo + F(1, 25*n**25)


p, P = F("3.141592"), F("3.141593")
a5, A5 = atan_interval(5)
a239, A239 = atan_interval(239)
assert p < 16*a5 - 4*A239 < 16*A5 - 4*a239 < P
log2 = F("0.693147")
log_partial = 2*sum(F(1, (2*j+1)*3**(2*j+1)) for j in range(12))
log_upper = F("0.693148")
assert log2 < log_partial < log_partial + F(9, 4*25*3**25) < log_upper
spin, kinetic, clr = 2, F(1, 2), F(116, 1000)

# Rozenblum-Solomyak (1997), (2), (4), (7), doi:10.5802/jedp.527.
# G(t)=(t-1/4)_+, heat kernel (4 pi t)^(-3/2), integral G(t)/t^(5/2)=8/3.
# Do not assume a decimal display of the Lieb constant rounds upwards.
# g(1) >= integral_{1/4}^8 (1-1/(4t)) P_31(t) dt, P_31 <= exp(-t)
# by the sign of the Taylor remainder. log(8/(1/4))=5 log(2).
def lieb_clr_bound():
    a, end = F(1, 4), 8
    denominator = end - a - 5*a*log_upper + sum(
        F((-1)**j, factorial(j)) * ((end**(j+1)-a**(j+1))/(j+1)
                                    - a*(end**j-a**j)/j) for j in range(1, 32))
    sqrt_pi_lower = F(isqrt(4*p*10**16//1), 10**8)
    assert denominator > 0 and 0 < sqrt_pi_lower**2 <= 4*p
    return ceil(F(8, 3)/(4*p*sqrt_pi_lower*denominator), 10**6)


assert lieb_clr_bound() <= clr
# Riesz order 1 by integrating the whole-space counting bound in energy.
# Factor 2 * 2^(3/2) for spin and kinetic, then integral_0^W (W-E)^(3/2).
clrSpin = ceil(spin * clr * 2 * root(2))
assert kinetic * 2 == 1 and clrSpin >= 4 * root(2) * clr
# Weyl coefficient after radial p-integration: spin*4pi/(2pi)^3
# times 2^(3/2) (1/3 - 1/5), in units of sqrt(2)/pi^2.
assert F(spin*4, 8)*2*(F(1, 3)-F(1, 5)) == F(4, 15)


def profile(j, window):
    # Partition in log r. On [R_j,qR_j] use cos and sin of h log(r/R_j).
    # R_0=b/Z, R_j=q^j R_0. The cosine at j=0 is the inner ball.
    # Extend chi_in by 1 below R_0. The j-th exterior member equals the
    # sine on interval j, the cosine on j+1 and 0 elsewhere, continuously.
    # Sum chi^2=1, sum |chi'|^2=h^2/r^2 outside R_0, zero inside.
    q = 2**j
    h2 = ceil((P/(2*j*log2))**2)
    # Unit L2-normalized even radial windows in the travel coordinate y,
    # zero outside [-1,1]. Gamma = integral |g'|^2.
    gamma = {"cos(pi*y/2)": P**2/4, "sqrt(15/16)*(1-y^2)": F(5, 2),
             "sqrt(3/2)*(1-|y|)": F(3)}[window]
    # g_ell(y)=g(y/ell)/sqrt(ell). Use translations over all of R and
    # measure dp dcentre/(2 pi) per spin. Dilation ell_j=16 sqrt(2 Z R_j)
    # gives Gamma/ell_j^2 <= w/L on the entire two-interval support,
    # L=2 Z r. No unweighted summation of overlapping Weyl volumes.
    return q, h2, ceil(gamma*q*q/256)


def turning_scale(x):
    # Smallest t on the grid with t^2 >= 3/B^(1/3) + 5/(4t).
    lo, hi = 0, 30000
    while hi-lo > 1:
        mid = (hi+lo)//2
        t = F(mid, 10000)
        if t**3 >= 3*t/x**4 + F(5, 4):
            hi = mid
        else:
            lo = mid
    return F(hi, 10000)


def budget(x, t, j, window):
    q, h2, w = profile(j, window)
    B = x**12  # B=2b, lower endpoint for L=2 Z r
    assert x >= 1 and w <= B and t**3 >= 3*t/x**4 + F(5, 4)
    # Negative trace (unsigned). IMS is applied to density matrices extended
    # by zero. Keep chi_in on the density matrix, truncate the attractive
    # potential, and use whole-space CLR. On its support r <= qb/Z and
    # W <= (1+h^2/B) Z/r since the IMS shift vanishes below b/Z.
    # No Neumann comparison and no localized CLR count.
    inner = ceil(clrSpin * 16*P/5 * root(q*B/2) * (1+h2/B)**2 * root(1+h2/B))

    # Exterior radial channels lambda=l(l+1), V=2r^2 Phi. A dot denotes
    # d/d log r. Newton: dot V=2V-2rQ, 0<=V<=2rQ<=L. Subharmonicity:
    # ddot V=3 dot V-2V+2r^4 Delta Phi >= 3 dot V-2V.
    # s=V-lambda+h^2+1/12, tau=t L^(2/3), D=sqrt(s^2+tau^2),
    # G=(s+D)/2, k=sqrt(G)/r, dy=k dr. For a localized radial psi set
    # v=sqrt(k) psi. Then integral |v_y|^2 dy = integral (|psi'|^2 +
    # curvature |psi|^2/r^2) dr. With u=(dot V-2s/3)/D, curvature =
    # -2/9+(5 dot V/12-ddot V/4-s/6)/D+(1/16+s/(4D))u^2
    # <= 1/12+3L/(4D)+5L^2/(16D^2) <= 1/12+G-s.
    # Thus the lower form is (|v_y|^2-|v|^2)/2. In the tight window
    # frame the symbol is (p^2-1-Gamma/ell^2)/2. Bessel gives the local
    # weight integral chi_j^2 k^2 |g_ell(y-centre)|^2 dy (dual of v).
    # Integrating centres gives chi_j^2 k^3 dr; sum chi_j^2 <= 1.
    # Spin times integral (1+epsilon-p^2)_+/2 dp/(2 pi) equals
    # 2/(3 pi) (1+epsilon)^(3/2). G is positive convex, hence so is
    # G^(3/2). Jensen on [l^2,(l+1)^2] shifts s by +1/2 since mean(z)
    # is lambda+1/2. Integrate G(s)^(3/2)
    # up to A=V+d using s=G-tau^2/(4G). Primitive:
    # 2 G^(5/2)/5 + tau^2 sqrt(G)/2. Subtract 2 V^(5/2)/5;
    # remainder <= d G^(3/2)+3 tau^2 sqrt(G)/4, G <= M L.
    d = h2 + F(7, 12)
    M = ceil(1 + d/B + t/(2*x**4))
    # (1+e)^(3/2)<=1+2e for 0<=e<=1. dr/r^3=4Z^2 dL/L^3.
    # Integral from B to infinity of L^(a-3) is B^(a-2)/(2-a).
    exterior = ceil(8/(3*p) * ((1+2*w/B)*root(M) *
                    (2*d*M/x**6 + F(9, 2)*t*t/x**2) + F(8, 5)*w/x**6))

    # Trial in each channel. f_l(V) averages sqrt((V-z)_+) on the same
    # angular band of width m=2l+1. Now k=f_l/r and dy=k dr. Pull back
    # the localized frame as chi_j sqrt(k) g_ell(y-centre) exp(i p y),
    # |p|<=1. Use one nondecreasing coordinate y(r)=integral k dr
    # per channel, including flat gaps. Substitution on {k>0} gives a
    # contraction per spin after summing chi_j^2<=1. At a turning point
    # sqrt(f) vanishes as eta^(3/4); W below controls the weak derivative.
    # Sum m f_l=2V^(3/2)/3, hence rho=chi_out^2 n_TF <= n_TF and
    # Tr gamma <= Z. The Hartree term decreases. Jensen controls f_l^3.
    # Angular energy cannot increase: the cumulative integral of
    # lambda-z from 0 through all bands to z equals -(z-lambda)^2/2.
    # Nuclear loss only on [0,qb/Z]. Envelope gradient in log r:
    # (dot chi-chi/2)sqrt(f)+chi dot V f'/(2sqrt(f)); sum chi dot chi>=0.
    nuclear = ceil(16/(3*p)*root(q*B))
    envelope = ceil((h2+F(1, 4))*4/(3*x**6))
    # W(v)=integral_0^v f'^2/f (zero where f=0). For eta=v-l^2 in
    # (0,m) integrand=3/(2m sqrt(eta)). For eta>=m, f>=2sqrt(eta)/3,
    # f'=1/(sqrt(eta)+sqrt(eta-m)). With s=sqrt(1-m/eta) the tail
    # is <= 3/sqrt(m) integral_0^1 s/((1+s)^2 sqrt(1-s^2)) ds
    # = 1/sqrt(m): s=sin theta, u=tan(theta/2) gives the integral
    # of 4u/(1+u)^4 over [0,1], equal to 1/3. Thus W<=4/sqrt(m).
    # Integrate L^-2 dot V dW by parts (truncate W' first).
    # 2 dot V-ddot V<=L, sum m W <=4(sqrt(L)+1)^(3/2) by Cauchy.
    # Boundary at B and integral contribute 1+4 in units B^(-1/4).
    fisher = ceil(5*(1+1/x**6)*root(1+1/x**6)/x**3)
    trialWindow = ceil(4*w/(5*x**6))
    trial = ceil(4/p*((root(envelope)+root(fisher))**2 + trialWindow))
    plus = ceil(nuclear+trial, 100)
    minus = ceil(inner+exterior, 100)
    return dict(q=q, window=window, h2=h2, w=w, x=x, b=B/2, t=t, M=M,
                inner=inner, exterior=exterior, nuclear=nuclear, envelope=envelope,
                fisher=fisher, trial_window=trialWindow, trial=trial,
                C_plus=plus, C_minus=minus, C_spec=plus+minus)


def reduction(C):
    A0 = ceil(81*P**2/8)
    kappa = ceil(2*root(2)*(F(1, 2)+16/(9*p)))
    field = ceil(2*root(F(16, 3))+root(15))
    K = C+4+kappa

    def bound(a):
        return 1 + 8*A0/a**3 + field*root(a*K) + root(25/(2*a))

    value, a = min((bound(F(i, 1000)), F(i, 1000)) for i in range(1000, 6001))
    return dict(a=a, A0=A0, kappa=kappa, field=field, K0=K,
                C_67=ceil(value, 100), exponent="6/7")


def main():
    windows = ("cos(pi*y/2)", "sqrt(15/16)*(1-y^2)", "sqrt(3/2)*(1-|y|)")
    rows = []
    for i in range(1000, 1601):
        x = F(i, 1000)
        t = turning_scale(x)
        rows.extend(budget(x, t, j, window) for j in range(1, 5) for window in windows
                    if profile(j, window)[2] <= x**12)
    best = min(rows, key=lambda row: (row["C_spec"], row["inner"]+row["exterior"]
                                      +row["nuclear"]+row["trial"], row["w"]))
    cert = dict(
        scope="scalar upper bounds conditional on radial form, trial and screening inputs",
        conventions=dict(spin=spin, kinetic=kinetic, trace="unsigned negative part",
                         B="E_neutral + unsigned_trace + D_TF", pi=[p, P], log2_lower=log2,
                         clr_source="https://doi.org/10.5802/jedp.527", clr_upper=lieb_clr_bound(),
                         clr_minus_laplacian=clr, clr_spin_half_kinetic=clrSpin),
        grid=dict(x="1000..1600 / 1000", b="x^12/2", q=[2, 4, 8, 16], windows=windows,
                  ell="16 sqrt(2 Z R_j)", a="1000..6000 / 1000", candidates=len(rows)),
        radial=best, reduction=reduction(best["C_spec"]),
        assumptions=["neutral TF radial Poisson equation and Newton charge bounds",
                     "whole-space CLR and IMS", "radial coherent frame and partial waves",
                     "Lieb trial principle", "configuration Coulomb and removal bounds"])
    output = Path(__file__).resolve().parents[1] / "c67_explicit_cert.json"
    result = json.dumps(cert, default=str, indent=2, ensure_ascii=False) + "\n"
    output.write_text(result, encoding="utf-8")
    print(result, end="")


if __name__ == "__main__":
    main()
