#!/usr/bin/env python3
"""Exact lower certificate for the witness in obstruction_witness.json.

Fourier convention: fhat(q)=int exp(-iq.x) f(x) dx and dnu=d^3q/(2pi)^3.
Write G_t(x)=(4*pi*t)^(-3/2) exp(-|x|^2/(4*t)). With the marks a_i/R_i
in the data file (R_i are uniformly spaced), set
  f_i = a_i^3 G_t * (1_{B(R_i)}-1_{B(R_{i-1})}), w=sum a_i^3 1_{shell_i}.
  S=int w, I=sum a_i int f_i, c=(1-4*eps)/(I*max(1,S)).
For a_i>=a_j put theta=a_j/a_i. At that theta add the radial density
  p_ij(u)=c h_ij (a_i/a_j^3) (f_i*f_j)(u/a_i), h_ii=1/2, h_ij=1 (i!=j).
Multiply the resulting density by 4*pi*u^2 du to obtain the measure. Add
  eps G_1(u) at theta=1, and (eps/9) G_(1+theta^-2)(u) dtheta, 0<theta<1.
These are smooth positive densities for u>0. The Fourier transform of each
p_ij equals c h_ij (a_i^4/a_j^3) fhat_i(a_i k) fhat_j(a_i k), where
  fhat_i(q)=a_i^3 exp(-t q^2) [V(R_i,q)-V(R_{i-1},q)],
  V(R,q)=4*pi*(sin(qR)-qR*cos(qR))/q^3, V(R,0)=4*pi*R^3/3.
The Gaussian additions have multipliers eps exp(-k^2) and
(eps/9) exp(-(1+theta^-2)k^2). No frequency cutoff enters the certificate.

Exact proof for the shell sector. The marginal A=c*S*I. The majorant M(r)
is c sum_i a_i int f_i(x) sum_j f_j(x+r e/a_i)/a_j^3 dx for any unit e,
by radial symmetry and the swap of the two labels. The inner sum is G_t
convolved with the indicator of the outer ball, hence is at most 1.
Thus M(r)<=c*I for every r. The exchange objective is c*D(G_t*w), where
D(x)=1/2 int x(z)x(y)/|z-y| dzdy. The Fourier formula for D and
1-exp(-2t k^2)<=2t k^2 give D(w)-D(G_t*w)<=4*pi*t*int w^2.

Full-spectrum proof. The following Gram identity also applies to a continuous
label a, replacing sums by integrals. For a Bochner character exp(i omega s)
let T_omega z(q)=sum_i fhat_i(q) a_i^(-1-i*omega) z(|q|/a_i).
Up to reversing the sign of omega, which has no effect on the argument,
the homogeneous K form is c||T_omega psi||^2_nu. This follows by the change
q=a_i k in the oriented cross term 2 theta^2 phat_theta(k)
conj(psi(k))psi(k/theta). The bilinear contact term is obtained by setting
one of the two profiles equal to 1. Completion of the square leaves the
contact coefficient 1-d_omega, d_omega=c||T_omega 1||^2_nu (add sectors).
All changes are valid for L^2(dnu) by bounded Fourier multipliers and finite
label dilations for the shells. For the continuum sector below,
||T psi|| <= ||psi|| int_0^1 a^(3+3/2-1) da. Plancherel and f_i>=0 imply
  d_omega <= c sum_ij (a_i a_j)^(-1) int f_i f_j <= M_shell(0)
by 2/(ab)<=a/b^3+b/a^3. The continuum Gaussian sector is the same construction
with marks a in (0,1), f_a(x)=a^6 G_1(ax), coefficient eps, ordered pairs
b=a theta, db=a dtheta. Integrating a^8 da gives the 1/9 multiplier above.
Its S=1/4, I=1/5, sup_y int f_a(y)/a^3 da<=G_1(0)/4. The theta=1 Gaussian
sector contributes 2 eps int exp(-k^2)|v0+psi(k)|^2 dnu to the square and
2 eps G_1(0) to d. Hence 1-d>=1-M(0)>0. For v0=0 and nonzero psi this last
Gaussian square is strictly positive. This proves positive definiteness of H
on R x L^2 (also C x L^2), for omega=0 first, then for every omega. Averaging
in the Bochner probability measure proves the claim for all normalized Phi.
The conclusion is strict quadratic-form positivity, with no uniform spectral
gap assumed. Integrating the master inequality gives C>=E since A,M<=1 and
the integrated regular form plus the contact cost is nonnegative.
"""

import argparse
import json
from fractions import Fraction as Q
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def atan_inverse_bounds(q, pairs=16):
    total = sum((Q((-1)**j, (2*j + 1) * q**(2*j + 1))
                 for j in range(2*pairs)), Q(0))
    return total, total + Q(1, (4*pairs + 1) * q**(4*pairs + 1))


def pi_bounds():
    a, b = atan_inverse_bounds(5)
    c, d = atan_inverse_bounds(239)
    # Machin's identity follows from the tangent addition formula, both sides in (0,pi/2).
    return 16*a - 4*d, 16*b - 4*c


def print_bound(x, digits=13, upper=False):
    scale = 10**digits
    z = x * scale
    n = -(-z.numerator // z.denominator) if upper else z.numerator // z.denominator
    return f"{n // scale}.{n % scale:0{digits}d}"


def shell_integrals(data):
    n = data["shell_count"]
    numerators = data["mark_numerators"]
    denominator = data["mark_denominator"]
    require(n > 0 and len(numerators) == n and denominator > 0,
            "invalid shell parameters")
    require(all(a > b for a, b in zip(numerators, numerators[1:]))
            and numerators[-1] > 0, "marks must be positive and strictly decreasing")
    h = Q(data["outer_radius_numerator"], data["outer_radius_denominator"] * n)
    require(h > 0, "nonpositive shell width")

    # s,i,l are S/pi, I/pi and ||w||_2^2/pi. d is D(w)/pi^2.
    # Newton's formula is D=4*pi*int w(r) m(r) r dr with m(r)=int_B(r) w.
    s = i = l = d = Q(0)
    for j, num in enumerate(numerators):
        a = Q(num, denominator)
        rho = a**3
        lo, hi = j*h, (j+1)*h
        b = Q(4, 3)*rho
        d += 4*rho*((s-b*lo**3)*(hi**2-lo**2)/2 + b*(hi**5-lo**5)/5)
        m = b*(hi**3-lo**3)
        s += m
        i += a*m
        l += rho*m
    require(min(s, i, l, d) > 0, "degenerate radial integrals")
    return s, i, l, d


def verify(data):
    plo, phi = pi_bounds()
    s, i, l, d = shell_integrals(data)
    t, eps = Q(data["heat_time"]), Q(data["slack"])
    require(t > 0 and 0 < eps < Q(1,4), "invalid heat time or slack")
    c_lo = (1-4*eps)/(phi*i*max(1, phi*s))
    c_hi = (1-4*eps)/(plo*i*max(1, plo*s))
    # Both background sectors have mass coefficient eps. G_1(0)<1.
    a_hi = 1-4*eps + eps*(2 + Q(1,20))
    m_hi = 1-4*eps + eps*(2 + Q(1,20))
    require(a_hi < 1 and m_hi < 1, "strict feasibility failed")
    require(d > 4*t*l, "heat loss estimate is vacuous")
    e_lo = c_lo*plo**2*(d-4*t*l)
    # int G_v(x)/|x| dx = 1/sqrt(pi*v) <= 1 for v>=1.
    e_hi = c_hi*phi**2*d + eps*(1+Q(1,36))
    lower = Q(data["claimed_lower"])
    target = Q(data["target_decimal"])
    require(e_lo > lower, "claimed lower bound failed")
    # The exact comparison uses the cube of 1.174*(3/4)*(6/pi)^(1/3).
    c_pref = Q(1174,1000)*Q(3,4)
    require(target**3 < c_pref**3*6/phi, "decimal target rounding check failed")
    require(c_pref**3*6/plo < Q('1.0924372145')**3,
            "exact Perdew-Sun upper comparison failed")
    if e_lo**3 > c_pref**3*6/plo:
        status = "feasible_above_exact_target"
    elif e_hi < target:
        status = "feasible_below_target"
    else:
        status = "target_comparison_unresolved"
    require(data["status"] == status, "archived status disagrees with exact comparison")
    print(f"shell_count={data['shell_count']} A_upper={print_bound(a_hi,13,True)} "
          f"sup_M_upper={print_bound(m_hi,13,True)}")
    print(f"E_interval=[{print_bound(e_lo)}, {print_bound(e_hi,upper=True)}]")
    print(f"unmodulated=positive_definite all_normalized_Bochner=positive_definite "
          f"contact_slack_lower={print_bound(1-m_hi)}")
    print("decimal_target=1.0924372144 exact_target_in=(1.0924372144,1.0924372145)")
    gap = "proved" if status == "feasible_above_exact_target" else "unproved"
    print(f"gap_unmodulated={gap} gap_modulated={gap} dual_below_target=unproved")


def audit_archives(directory):
    """Exact negative direction for the particular two repository spectra.

    Use v0=0, psi=indicator([200*pi,200*pi+10^-8]). Off-diagonal bin
    contributes only for 1-theta<10^-8/600. All checks below use the exact
    binary rationals of the archived floats and analytic bounds; no FFT.
    """
    import numpy as np

    def rationals(x):
        require(x.dtype == np.float64, "unexpected archive number type")
        return [Q.from_float(float(v)) for v in x.ravel()]

    p_lo, p_hi = pi_bounds()
    dk = Q(1,10**8)
    for name in ("primal_unmod.npz", "primal_mod.npz"):
        with np.load(directory / name, allow_pickle=False) as f:
            u = rationals(f["u_edges"])
            theta = rationals(f["th_edges"])
            x = rationals(f["p_sol"])
        n = len(u)-1
        cut = n*(len(theta)-1)
        require(0 < theta[0] < theta[-1] == 1 and all(a<b for a,b in zip(theta,theta[1:])),
                "unexpected theta partition")
        require(len(x) == cut+n+3 and min(x) >= 0, "unexpected source coefficients")
        require(u[0] == 0 and u[-1] < 3 and all(b-a >= Q(1,50) for a,b in zip(u,u[1:])),
                "unexpected radial partition")
        require(all(abs(v - Q(round(100*v),100)) < Q(1,10**12) for v in u),
                "edge alignment failed")
        require(x[cut] >= Q(1,5) and max(x[:cut]) <= 13 and sum(x[-3:]) < 1,
                "source bounds failed")
        # For any edge R and k in the band, |kR-2pi*n| <= eta.
        eta = 200*p_hi/10**12 + 3*dk
        require(600 < 200*p_lo and 200*p_hi+dk < 630, "band estimate failed")
        err = 2*eta/600 + 3*eta**2/2
        require(err < min(b-a for a,b in zip(u,u[1:]))/2, "endpoint error too large")
        # Multiplying a shell transform by k^2/(4*pi) gives the endpoint
        # difference of sin(kR)/k - R cos(kR), <= -(b-a)/2 on this band.
        negative = -4*p_lo*Q(1,5)*(u[1]-u[0])/(2*630**2)
        # Widths 1.5,5,20 are from the source's fixed Gaussian dictionary.
        # (pi/s)^(3/2)<8, exp(-k^2/(4s))<=6/4500^3 by the exponential series.
        gaussian = Q(48,4500**3)
        offdiag = Q(4,3)*p_hi*3**3*13*dk/600
        cap = negative + gaussian + offdiag
        require(cap < 0, "negative direction failed")
        print(f"{name} H(0,psi)/(2*||psi||^2) < -{print_bound(-cap,15)}")


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--audit-saved", action="store_true",
                        help="also check two archived bin candidates in the parent directory")
    args = parser.parse_args()
    verify(json.loads((here / "obstruction_witness.json").read_text()))
    if args.audit_saved:
        audit_archives(here.parent)
