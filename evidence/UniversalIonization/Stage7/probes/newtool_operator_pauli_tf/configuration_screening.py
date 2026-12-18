"""Arithmetic for a unit-Laplacian, spin-two atomic ionization bound.

Analytic inputs: Pauli 0<=gamma<=1, Lieb's maximum-ionization bound, the
hydrogen spectrum, the unweighted kinetic Lieb-Thirring inequality with
constant at least 1, neutral TF existence/Euler equation, Newton's theorem,
and Lieb's density-matrix trial principle. No assumption on a two-body
density, radiality of the quantum state, or Scott expansion.

Write D(f)=1/2 int f(x)f(y)/|x-y|, n for neutral TF density, and
k=(3/5)(3*pi^2)^(2/3). Let psi be a normalized eigenstate of eigenvalue
E<=E_{N-1}, Z>=1. If N-1<Z the conclusion is immediate. Otherwise N<=3Z
by the linear removal argument. The same conclusion for a threshold
eigenstate follows by replacing |x| with min(|x|,L) in the multiplier
identity, then taking L to infinity (or use the positive |x| kinetic
form via cutoff). Even the coarser N<=2Z+1 suffices.

1. Kinetic allowance. Drop electron repulsion and write H>=T/2+
sum(-Delta_i/2-Z/r_i). The hydrogen levels -Z^2/(2j^2) hold 2j^2
electrons. Bound the first floor(Z^(1/3)) shells by filling all of
them, and use the next energy on at most N remaining electrons.
Thus E>=T/2-(1+3/2)Z^(7/3); E<=0 gives T<=5Z^(7/3).

2. Configuration error. Use h=Z^(-7/11), g(x)=sqrt(15/(2*pi))*(1-|x|)_+,
eta(x)=h^(-3)*g(x/h)^2. Let m_X=sum_i eta(.-x_i), m=E_psi[m_X]=rho*eta.
The coherent resolution with translates/modulates of g_h, integrating both
spin states with dp/(2*pi)^3, gives T+10N/h^2>=k int m^(5/3): fill the
lowest momenta for each center, since each occupation lies in [0,1].
Newton bounds the interpacket Coulomb potential by the point potential,
so the pair energy is at least E_psi[D(m_X)]-N D(eta).
D(eta)<=5/(4h) from half its maximal potential at zero. The nuclear
smearing error is at most Z ||rho||_(5/3) (8*pi)^(2/5) h^(1/5),
since the potential difference is supported on B_h and at most 1/r.
The kinetic LT constant exceeds 1, so ||rho||_(5/3)<=5^(3/5) Z^(7/5).
Linearizing k int m^(5/3) at n using (5k/3)n^(2/3)=Z/r-n*1/r
leaves E_TF+E_psi[D(m_X-n)] after adding the Coulomb terms.
Consequently E>=E_TF+E_psi[D(m_X-n)]-44 Z^(25/11).

3. Energy upper bound. For the trial density matrix fill |p|^2<=
(3*pi^2*n(q))^(2/3) in the same coherent resolution. It has trace Z,
density n*eta and kinetic energy k int n^(5/3)+10Z/h^2.
D(n*eta)<=D(n), exchange only lowers trial energy. Pad the trial to
N-1 at infinity as in Lieb RMP (5.3)-(5.13) if its trace is smaller.
The nuclear loss is <=(8/(3*pi)) Z^(5/2) h^(1/2), since
n(x)<=(Z/|x|)^(3/2)/(3*pi^2). Thus E<=E_{N-1}<=E_TF+11 Z^(25/11).
In particular E_psi K<=55 Z^(25/11)<=64 Z^(25/11), K=D(m_X-n).
For the unsmeared density, D(rho-m)<=int rho ((1/r-eta*1/r)*rho)
<=N ||rho||_(5/3)(8*pi)^(2/5)h^(1/5)<=30 Z^(25/11).
Jensen and the triangle inequality give D(rho-n)<=196 Z^(25/11).

4. Exterior removal. Define xi(r)=clip(2-r/R,0,1) and
theta(r)=clip(r/R-4,0,1), M=sum_i theta(r_i)^2. For |x|>=4R let
F_x(y)=xi(|y|)|x|/|x-y|, extended by zero off B_(2R).
Its global Lipschitz constant is <=3/R; its gradient is supported
in B_(2R). The factor |x|/|x-y|<=2 and its gradient <=1/R there.
Coulomb duality |int f(m_X-n)|<=sqrt(K/(2*pi))*||grad f||_2
and translation by <=h imply for each electron with theta_i>0,
sum_j F_{x_i}(x_j)>= Z-3240/R^3-7 sqrt(R K)-3Nh/R.
Here F_{x_i}(x_i) is zero by support. Newton gives int F_x n=int xi n.
For the TF tail use phi<=81*pi^2/r^4: it solves Delta phi=4/(3*pi)
phi^(3/2) away from 0, and the singular power is a supersolution by
comparison at zero and infinity. Integrating n=phi^(3/2)/(3*pi^2)
gives int_{r>R} n<=324*pi^2/R^3.

Since xi+theta^2<=1, the remaining outer/outer pairs contribute
at least (M^2-M)/2 by (r_i+r_j)/|x_i-x_j|>=1. The localized
eigenvalue equation has nonnegative H_{N-1}-E term and kinetic
localization loss <=7N/R: use multiplier min(r,L)theta^2, L>=5R;
|grad(theta sqrt(min(r,L)))| <= (sqrt(5)+1/4)/sqrt(R).
Let L tend to infinity by monotone convergence of the pair term and
dominated convergence of the nuclear term. This also handles a
normalizable threshold eigenstate without assuming a finite first moment.
Writing S=(E_psi M^2)^(1/2), Cauchy-Schwarz gives
S^2/2 <= (1/2+3240/R^3+3Nh/R+7 sqrt(R E_psi K))*S+7N/R.
For H=1-theta^2, Lip H<=2/R and grad H is supported on 4R<r<5R,
so sum_i H(x_i)<= Z+13 sqrt(R K)+2Nh/R by the same dual estimate.
Add the two bounds with E M<=S and S^2<=aS+b => S<=a+sqrt(b).
This gives N-Z<=1+6480/R^3+8Nh/R+27 sqrt(R E_psi K)+sqrt(14N/R).
Take R=4 Z^(-25/77), giving N-Z<=544 Z^(75/77).

Conditional Scott-order version: if the configuration estimate is instead
E K<=C Z^2 with the radial mollifier supported in d<=Z^(-3/7), take
R=Z^(-2/7) in the exterior inequality. Then
N-Z<=(6512+27 sqrt(C)) Z^(6/7). This hypothesis is stronger than
D(rho-n)<=C Z^2, even at the same numerical constant.

Threshold detail for the preliminary bound N<=2Z+1: apply the bounded
multiplier min(r,L) to the removal equation, in the localized form with
sqrt(min(r,L)). Hardy gives int |grad(sqrt(w)psi)|^2 >=
(1/4) int w |psi|^2/r^2 >= int |grad sqrt(w)|^2 |psi|^2.
Approximate at zero if needed (the integrable 1/r term is finite).
After summation and monotone convergence, N(N-1)/2<=ZN.

The exact crossing below compares unrounded real right-hand sides on
integer Z>=1. Clearing powers with y=Z^(1/231) gives the polynomial
P(y)=(5343/94657)y^154-544y^148+162/25. Its derivative changes
sign once on (0,infty); P(1)<0 and P(10)>0. The upper interval
endpoint raised to 231 and the lower one have the same integer part.
"""
from fractions import Fraction as F
from pathlib import Path
import json


def arithmetic():
    pi_hi = F(22, 7)
    p = F(25, 11)
    h = F(-7, 11)
    radius = -p / 7
    alpha = -3 * radius
    assert 5**3 * (8 * pi_hi)**2 < 10**5
    assert 30 + 10 + F(15, 4) <= 44
    assert 8 < 3 * 3
    assert 44 + 11 <= 64
    assert 1 - 2*h == F(12, 5) + h/5 == p
    assert max(1-h, F(5, 2)+h/2) <= p
    assert 324*pi_hi**2 < 3240
    assert 48 < 7**2 and F(8*61, 3) < 13**2
    assert (F(9, 4) + F(1, 4))**2 < 7 and F(9, 4)**2 > 5
    assert (p+radius)/2 == alpha
    assert max(1+h-radius, (1-radius)/2) <= alpha
    assert F(13, 4)**2 >= F(42, 4)
    prefactor = 1 + F(6480, 4**3) + F(8*3, 4) + 27*16 + F(13, 4)
    assert prefactor == F(1087, 2) < 544
    return {
        "configuration_C": 64, "configuration_C_before_rounding": 55,
        "unsmeared_density_C": 196, "energy_exponent": str(p),
        "delta": str(F(7, 3)-p), "packet_radius_exponent": str(h),
        "exterior_radius_prefactor": 4, "exterior_radius_exponent": str(radius),
        "charge_exponent": str(alpha), "charge_prefactor": 544,
        "charge_prefactor_before_rounding": str(prefactor),
        "conditional_Scott_order": {"assumptions":"E K <= C Z^2 and packet radius <= Z^(-3/7)",
                                    "charge_bound":"(6512+27 sqrt(C)) Z^(6/7)"},
        "comparison_exponents_if_configuration_and_smearing_errors_suffice":
        {str(d): str(1-3*d/7) for d in (F(1,30),F(2,33),F(2,9),F(1,3),F(2,3))},
    }


def crossover():
    a, b = 25*5343, 25*94657*544
    c = 162*94657
    scale = 10**170
    p6, p154 = scale**6, scale**154
    def sign(i):
        return (a*i**6-b*p6)*i**148+c*p154
    lo, hi = scale, 10*scale
    assert sign(lo) < 0 < sign(hi)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if sign(mid) < 0:
            lo = mid
        else:
            hi = mid
    n = lo**231 // scale**231
    assert n == hi**231 // scale**231
    return {"first_integer_Z": str(n+1), "y_denominator": str(scale),
            "y_lower_numerator": str(lo), "y_upper_numerator": str(hi),
            "polynomial_coefficients_descending_nonzero": [a, -b, c],
            "nonzero_degrees": [154, 148, 0]}


if __name__ == '__main__':
    result = arithmetic()
    result["crossover_against_three_channel"] = crossover()
    result["Z_118"] = {"new": 118+544*118**(75/77),
                       "three_channel": 100000/94657*118+162/25*118**(1/3)}
    result["verification"] = {"constant_arithmetic": "passed",
                              "crossover_rational_isolation": "passed",
                              "Lean": "not_run", "independent_review": "not_run"}
    Path(__file__).with_name("configuration_screening.json").write_text(
        json.dumps(result, indent=2)+"\n")
    print("E K <= 64 Z^(25/11); N-Z <= 544 Z^(75/77)")
    print("first integer crossing:", result["crossover_against_three_channel"]["first_integer_Z"])
