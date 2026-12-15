"""Stage 8D Thomas-Fermi virial identities (symbolic, exact).

The Stage 8D obstruction constant Lcrit is a scale-free consequence of the TF
virial system, so no ODE shooting is needed (and the neutral TF profile is a
separatrix whose forward integration is ill-conditioned anyway).  We verify the
identities algebraically from:

  EL (neutral, chemical potential 0):  (5/3) C_TF n^{2/3} = Phi,
      integrated against n:   (5/3) T = int n Phi =: P,  with  P = A - 2D;
  dilation stationarity n_lambda = lambda^3 n(lambda .):  2T = A - D;
  n = c Phi^{3/2}  =>  P = int n Phi = c int Phi^{5/2} = c j,  c = 2^{3/2}/(3 pi^2).

Here T = kinetic, A = int n/r (nuclear attraction energy / Z scaling),
D = direct Coulomb self-energy, E = T - A + D the TF energy.  Solving gives

  D = T/3,  A = 7T/3,  E = -T,  P = c j = 5T/3,

and the critical Lieb-Thirring constant

  Lcrit = (e - d)/j = (T - D)/(P/c) = ((2/3)T)/((5T/3)/c) = 2c/5,

independent of the overall scale (T cancels).

Run:  PYTHONDONTWRITEBYTECODE=1 python3 -B tf_virial.py
"""
import json

import sympy as sp

T, A, D, P, c, j = sp.symbols("T A D P c j", positive=True)
E = sp.Symbol("E", real=True)   # E = -T is negative, must not be forced positive

# the two virial relations plus the two definitions
eqs = [
    sp.Eq(2 * T, A - D),            # dilation stationarity
    sp.Eq(sp.Rational(5, 3) * T, P),  # EL integrated against n
    sp.Eq(P, A - 2 * D),            # P = int n Phi = int n (Z/r) - 2 D(n)
    sp.Eq(E, T - A + D),            # TF energy
    sp.Eq(P, c * j),                # n = c Phi^{3/2}  =>  int n Phi = c j
]
sol = sp.solve(eqs, [A, D, P, E, j], dict=True)
assert len(sol) == 1, sol
s = sol[0]

assert sp.simplify(s[D] - T / 3) == 0
assert sp.simplify(s[A] - 7 * T / 3) == 0
assert sp.simplify(s[E] + T) == 0
assert sp.simplify(s[P] - 5 * T / 3) == 0
assert sp.simplify(s[j] - 5 * T / (3 * c)) == 0

Lcrit = sp.simplify((T - s[D]) / s[j])
assert sp.simplify(Lcrit - 2 * c / 5) == 0

# physical c and its directed-rounding image (matches stage8d_exact.py)
c_phys = 2 ** sp.Rational(3, 2) / (3 * sp.pi ** 2)
Lcrit_phys = sp.simplify((2 * c_phys) / 5)

out = dict(
    virial_system=["2T = A - D", "(5/3)T = P", "P = A - 2D", "E = T - A + D", "P = c j"],
    solution=dict(D="T/3", A="7T/3", E="-T", P="5T/3", j="5T/(3c)"),
    Lcrit_symbolic=str(Lcrit),
    Lcrit_equals_2c_over_5=True,
    c_phys="2^(3/2)/(3 pi^2)",
    c_phys_float=float(c_phys),
    Lcrit_phys="4 sqrt(2)/(15 pi^2)",
    Lcrit_phys_float=float(Lcrit_phys),
    obstruction=dict(
        bound="B(Z) <= E(Z,Z) + L * (int Phi^{5/2}) + D(n) for any valid Lieb-Thirring L",
        leading="B(Z) <= j (L - Lcrit) Z^{7/3} + O(Z^{5/3})",
        conclusion=("the Lieb-Thirring/Lieb-Oxford route gives a Z^{5/3} ceiling on B "
                    "only if L = Lcrit to relative accuracy O(Z^{-2/3}); any fixed "
                    "L > Lcrit leaves B = Omega(Z^{7/3}), so this route alone cannot "
                    "reach the 5/3 remainder uniformly in Z"),
    ),
)
with open("tf_virial.json", "w") as fh:
    json.dump(out, fh, indent=2)
print(json.dumps(out, indent=1))
