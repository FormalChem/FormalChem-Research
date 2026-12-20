"""Sharp minimax for zero residual (form-PSD screens, fixed total mass N>0).

By Frank and Lieb, arXiv:1010.5821, (1.1)-(1.2), Theorem 2.1,
D(a f) <= C* ||a f||_(6/5)^2 <= C* N^(2/3) ||f||_2^2,
C* = (2/3)(4/sqrt(pi))^(2/3). Taking zero screen and price gives this
upper bound. Conversely use the truncated bubble (1+r^2)^(-3) of mass
N-e on radius R with the unit vector f=sqrt(rho/(N-e)) there. In the
untruncated limit this saturates both HLS and Holder. Write q=int a f.
Put e in k=1 or 2 uniform balls of radius S a distance 3S+R from the core,
on perpendicular axes for k=2. Modify f by -q a/G on these balls,
G=int_halos a^2=k^(1/3) e^(2/3) (4pi/3)^(1/3) S. Then <a,f_new>=0
kills *every* price update and ||f_new||^2=1+q^2/G. Newton's theorem gives
the quotient below. First S -> infinity, then R -> infinity, then e -> 0
give C* N^(2/3). This proves the exact supremum already for two or three
radial components. No search over a finite family of shapes is needed to
establish the supremum. All witnesses have bounded compact support.

On bounded supports there is no maximizer, by the HLS equality condition.
Even if all finite-mass profiles are allowed, equality would require the
full bubble by compactness of B (truncate a in L^3 and use HLS). Its
positive top eigenvector u=sqrt(rho/N) is simple by strict positivity
and the equality conditions. A positive price supported on a distant
bounded annulus has strictly negative directional derivative of the
objective at zero, as rho/I - <a,u> a u < 0 there. The supremum is thus
a limit also in this broader class. For a or a*mu outside L^2 the
rank-two expression needs a form convention. It suffices to use test
functions supported where |x|, 1/a, a and mu are bounded (otherwise an
arbitrary measurable price need not define a bounded operator). For a
finite-cost price, truncate both the core and halo test functions to
these sets and recompute q,G there so orthogonality holds exactly. The
quotient converges by L^2 convergence and boundedness of B. Zero price
is available for the upper bound.

A separate elementary obstruction uses the uniform unit ball and f=x_1.
Inside the ball K*f=2*pi*x_1*(1/3-r^2/5), from Poisson and matching
the exterior dipole. Thus its B quotient is (4*pi/21)(3N/(4*pi))^(2/3).
It diverges with N and is price independent. None of these projected
vectors need obey the pointwise product/positivity constraints on holes.
"""
from fractions import Fraction as Q
from math import pi, sin, atan, sqrt
from spectral import PS


def sharp(N):
    return (2/3)*(4*N/sqrt(pi))**(2/3)


def trial(N,k,R,S,e):
    M = N-e
    z = atan(R)
    norm = 4*pi*(z/8-sin(4*z)/32)
    A = (M/norm)**(5/6)/sqrt(M)
    q = 4*pi*A*R**3/(3*(1+R**2)**1.5)
    energy = (4*pi*A)**2*(z-sin(2*z)/4-sin(4*z)/4+sin(6*z)/12)/48
    G = k**(1/3)*e**(2/3)*(4*pi/3)**(1/3)*S
    d = 3*S+R
    halo = q*q*(.6/(k*S)+(k-1)/(2*k*sqrt(2)*d))
    val = (energy+halo-q*q/d)/(1+q*q/G)
    return dict(centers=k+1,N=N,R=R,S=S,e=e,d=d,projected_trial=val,
                sharp_sup=sharp(N),shortfall=sharp(N)-val,minus_PS=val-PS)


def record():
    ratio = Q(4096,2187)/Q(1174,1000)**3
    # pi > 3 makes the cube of the N=64 dipole quotient larger than
    # the displayed rational, while the PS cube is bounded from above.
    dipole = Q(4*9*64**2*3,21**3)
    ps_upper = Q(81,32*3)*Q(1174,1000)**3
    return dict(formula='(2/3)*(4*N/sqrt(pi))^(2/3)',
                reference='https://arxiv.org/pdf/1010.5821 (1.1)-(1.2), Theorem 2.1',
                sharp_N1_cube_over_PS_cube=str(ratio), infimum_over_prices=True,
                N64_dipole_cube_lower=str(dipole),PS_cube_upper=str(ps_upper),
                N64_strict=dipole>ps_upper, N1_sup_strict=ratio>1,
                sequence=[trial(k+1,k,10**j,10**(3*j),10.**(-j))
                          for k in (1,2) for j in range(1,6)])
