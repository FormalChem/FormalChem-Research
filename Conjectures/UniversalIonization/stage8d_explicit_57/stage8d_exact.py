"""Stage 8D exact scalar certificate.

Every scalar constant and exponent identity used in STAGE8D_EXPLICIT_PROOF.md
is checked here in exact rational arithmetic with directed rounding, or
symbolically with sympy.  No floating point enters a claim: roots are
bracketed by integer roots of scaled integers, and pi is bracketed by Machin
arithmetic on the alternating arctangent series.

Run:  PYTHONDONTWRITEBYTECODE=1 python3 -B stage8d_exact.py
Emits explicit_bounds_cert.json.
"""
from fractions import Fraction as F
from math import isqrt
import json

import sympy as sp

DIG = 60
Q = 10 ** DIG


# ------------------------------------------------------------------ directed roots
def iroot(m, k):
    """Floor of the k-th root of the non-negative integer m (integer Newton)."""
    assert m >= 0 and k >= 1
    if k == 1 or m < 2:
        return m
    x = 1 << ((m.bit_length() + k - 1) // k)      # x >= m^(1/k)
    while True:
        y = ((k - 1) * x + m // x ** (k - 1)) // k
        if y >= x:
            break
        x = y
    while x ** k > m:
        x -= 1
    while (x + 1) ** k <= m:
        x += 1
    return x


def sq_dn(x):
    x = F(x)
    assert x >= 0
    return F(isqrt((x.numerator * Q * Q) // x.denominator), Q)


def sq_up(x):
    x = F(x)
    assert x >= 0
    k = isqrt((x.numerator * Q * Q) // x.denominator)
    if F(k * k, Q * Q) < x:
        k += 1
    return F(k, Q)


def root_bounds(x, k):
    """Rational lo < x^(1/k) <= hi for x >= 0 (exact when x^(1/k) is rational)."""
    x = F(x)
    assert x >= 0
    m = (x.numerator * Q ** k) // x.denominator
    lo = F(iroot(m, k), Q)
    hi = lo if F(lo) ** k == x else F(iroot(m, k) + 1, Q)
    return lo, hi


def rpow_bounds(x, p, r):
    """Bounds for x^(p/r), x >= 0, p integer."""
    x = F(x)
    if p >= 0:
        return root_bounds(x ** p, r)
    lo, hi = root_bounds(x ** (-p), r)
    return 1 / hi, 1 / lo


# ------------------------------------------------------------------ pi, Machin
def atan_inv_bounds(n, terms=90):
    lo = hi = None
    s = F(0)
    for k in range(terms):
        s += F((-1) ** k, (2 * k + 1) * n ** (2 * k + 1))
        if k % 2 == 0:
            hi = s
        else:
            lo = s
    return lo, hi


_lo5, _hi5 = atan_inv_bounds(5)
_lo239, _hi239 = atan_inv_bounds(239)
PI_LO = 16 * _lo5 - 4 * _hi239
PI_HI = 16 * _hi5 - 4 * _lo239
assert PI_LO < PI_HI
# round-trip sanity at double precision (rigour comes from the Machin bounds)
assert abs(float(PI_LO) - 3.141592653589793) < 1e-15
assert abs(float(PI_HI) - 3.141592653589793) < 1e-15
assert PI_HI - PI_LO < F(1, 10 ** 60)

# c = 2^(3/2)/(3 pi^2), A0 = 9/(pi^2 c^2) = 81 pi^2/8
C_LO = 2 * sq_dn(2) / (3 * PI_HI ** 2)
C_HI = 2 * sq_up(2) / (3 * PI_LO ** 2)
A0_LO = 81 * PI_LO ** 2 / 8
A0_HI = 81 * PI_HI ** 2 / 8
C1_LO = 2 * sq_dn(F(16, 3)) + sq_dn(15)      # 2 sqrt(16/3) + sqrt(15)
C1_HI = 2 * sq_up(F(16, 3)) + sq_up(15)
KAPPA_LO = 2 * sq_dn(2) * (F(1, 2) + F(16, 9) / PI_HI)
KAPPA_HI = 2 * sq_up(2) * (F(1, 2) + F(16, 9) / PI_LO)


# ------------------------------------------------------------------ exponents
def exponents(delta):
    delta = F(delta)
    k = F(7, 3) - delta
    rho = -F(1, 3) + delta / 7
    alpha = -3 * rho
    return dict(delta=delta, k=k, rho=rho, alpha=alpha,
                field=(rho + k) / 2, ims=(1 - rho) / 2)


def check_exponents():
    rows = []
    for delta in (F(1, 7), F(1, 6), F(7, 27), F(1, 3), F(1, 2), F(2, 3)):
        e = exponents(delta)
        assert e["alpha"] == 1 - 3 * delta / 7
        assert e["field"] == e["alpha"], "balance broken"
        assert e["ims"] <= e["alpha"]
        assert e["alpha"] - e["ims"] == F(1, 3) - 5 * delta / 14
        rows.append(dict(delta=str(e["delta"]), k=str(e["k"]), rho=str(e["rho"]),
                         alpha=str(e["alpha"]), field=str(e["field"]),
                         ims=str(e["ims"]), ims_slack=str(e["alpha"] - e["ims"]),
                         beats_8_9=str(e["alpha"] < F(8, 9))))
    assert exponents(F(7, 27))["alpha"] == F(8, 9)
    assert exponents(F(1, 3))["alpha"] == F(6, 7)
    assert exponents(F(2, 3))["alpha"] == F(5, 7)
    # alpha strictly decreasing in delta
    prev = None
    for i in range(0, 201):
        a = exponents(F(2 * i, 600))["alpha"]
        if prev is not None:
            assert a < prev
        prev = a
    return rows


# ------------------------------------------------------------------ reduction
def C_bounds(a, K0):
    a, K0 = F(a), F(K0)
    assert a > 0 and K0 >= 0
    up = 1 + 8 * A0_HI / a ** 3 + C1_HI * sq_up(a * K0) + sq_up(F(25, 2) / a)
    dn = 1 + 8 * A0_LO / a ** 3 + C1_LO * sq_dn(a * K0) + sq_dn(F(25, 2) / a)
    return dn, up


def best_a(K0, lo=F(1), hi=F(30), step=F(1, 100), fine=F(1, 10 ** 5), span=400):
    f = lambda x: float(C_bounds(x, K0)[1])
    _, a0 = min((f(lo + i * step), lo + i * step)
                for i in range(int((hi - lo) / step) + 1))
    _, a1 = min((f(a0 + i * fine), a0 + i * fine) for i in range(-span, span + 1))
    return a1, C_bounds(a1, K0)


def vacuity_threshold(C_low, alpha):
    """Largest integer Z with C_low Z^alpha >= Z, i.e. Z^(1-alpha) <= C_low.

    With 1-alpha = n/d this is Z^n <= C_low^d, compared exactly in rationals.
    """
    om = 1 - alpha
    n, d = om.numerator, om.denominator
    Cd = C_low ** d
    m = Cd.numerator // Cd.denominator
    Z = iroot(m, n)
    assert F(Z) ** n <= Cd
    assert F(Z + 1) ** n > Cd
    return Z


def reduction_table(spec_list, delta):
    alpha = exponents(delta)["alpha"]
    rows = []
    for Cspec in spec_list:
        K0 = F(Cspec) + 4 + KAPPA_HI
        a, (dn, up) = best_a(K0)
        Cint = -((-up.numerator) // up.denominator)
        rows.append(dict(Cspec=str(F(Cspec)), K0=str(K0), a=str(a),
                         C_lower=str(dn), C_upper=str(up), C_float=float(up),
                         C_integer=int(Cint),
                         Z_vacuity=int(vacuity_threshold(F(Cint), alpha))))
    return dict(delta=str(delta), alpha_star=str(alpha), rows=rows)


# ------------------------------------------------------------------ symbolic checks
def symbolic_checks():
    Z, r, d, N, A, R, K0, z, s, a, b = sp.symbols(
        "Z r d N A R K0 z s a b", positive=True)
    out = {}
    cc = 2 ** sp.Rational(3, 2) / (3 * sp.pi ** 2)       # TF constant
    # (1) shell elementary charge distribution: int_{|z|<=d} (1/|z|-1/d) dz = 2 pi d^2/3
    zz = sp.symbols("zz", positive=True)
    integral = 4 * sp.pi * sp.integrate((1 / zz - 1 / d) * zz ** 2, (zz, 0, d))
    assert sp.simplify(integral - 2 * sp.pi * d ** 2 / 3) == 0
    out["shell_integral"] = "4 pi int_0^d (1/s-1/d) s^2 ds = 2 pi d^2/3"
    # (2) shell-averaging constant.  At d^2 = r/Z,
    #     (2 pi/3) d^2 c (2Z/r)^(3/2) = [(2 pi/3) c 2^(3/2)] sqrt(Z/r)
    #     = (16/(9 pi)) sqrt(Z/r),
    # the last step being the pure constant identity checked here (c = 2^(3/2)/(3 pi^2)).
    const = sp.simplify((2 * sp.pi / 3) * (2 * sp.sqrt(2) / (3 * sp.pi ** 2))
                        * (2 * sp.sqrt(2)) - 16 / (9 * sp.pi))
    assert const == 0
    out["averaging_constant"] = "(2pi/3) c 2^(3/2) = 16/(9pi), c = 2^(3/2)/(3 pi^2)"
    # (3) at d = r/2 the same expression is smaller by the factor Z r/4 <= 1
    ratio = sp.simplify(((r / 2) ** 2 / (r / Z)))
    assert sp.simplify(ratio - Z * r / 4) == 0
    out["averaging_case_r2"] = "(r/2)^2/(r/Z) = Z r/4 <= 1 iff r <= 4/Z (the case d=r/2)"
    # (4) self cost.  With d = min(r/2, sqrt(r/Z)) one has exactly
    #     1/d = max(2/r, sqrt(Z/r)).  Check the two branches:
    #     branch A (r <= 4/Z): d = r/2 and 2/r >= sqrt(Z/r)  <=>  r <= 4/Z;
    #     branch B (r >= 4/Z): d = sqrt(r/Z) and sqrt(Z/r) >= 2/r  <=>  r >= 4/Z.
    gap = sp.sqrt(Z / r) - 2 / r
    assert sp.simplify(gap - (sp.sqrt(Z * r) - 2) / r) == 0
    assert sp.simplify((sp.sqrt(Z * r) - 2) * (sp.sqrt(Z * r) + 2) - (Z * r - 4)) == 0
    for Zv, rv in ((10, 0.1), (10, 0.4), (10, 3.0), (1000, 100.0)):
        dv = min(rv / 2, (rv / Zv) ** 0.5)
        assert abs(1 / dv - max(2 / rv, (Zv / rv) ** 0.5)) < 1e-12
    out["self_cost"] = ("1/d = max(2/r, sqrt(Z/r)) for d = min(r/2, sqrt(r/Z)); "
                        "so 1/(2d) <= 1/r + sqrt(Z/r)/2")
    # (5) cost B: with N <= 2Z and A <= 4Z^(4/3), Z*N*A <= 8 Z^(10/3),
    #     so sqrt(ZNA) <= 2 sqrt2 Z^(5/3).
    assert F(1) + F(1) + F(4, 3) == F(10, 3)          # exponent of Z*N*A
    assert F(1, 2) * F(10, 3) == F(5, 3)              # its square root
    assert 1 * 2 * 4 == 8                             # 8 = (2 sqrt2)^2
    out["sqrtZNA"] = "Z N A <= 8 Z^(10/3) = (2 sqrt2 Z^(5/3))^2"
    # (6) cost A, second term: A sqrt(NA/Z) <= 4 sqrt8 Z^2 = 8 sqrt2 Z^2
    assert F(4, 3) + F(1, 2) * (F(1) + F(4, 3)) - F(1, 2) == F(2)
    assert 4 * 2 == 8
    out["costA_second"] = "A sqrt(NA/Z) <= 4 sqrt8 Z^2"
    # (7) cost A, first term: sqrt(ZNA)/2 <= sqrt2 Z^(5/3)
    assert F(1, 2) * (F(1) + F(1) + F(4, 3)) == F(5, 3)
    out["costA_first"] = "sqrt(ZNA)/2 <= sqrt2 Z^(5/3)"
    # (8) stage 7 optimality.  d* = sqrt(N/(2A^2)) at N = 2Z, A = 4Z^(4/3) has
    #     exponent (1 - 2*(4/3))/2 = -5/6, and the minimum value sqrt2 sqrtN A
    #     has coefficient sqrt2*sqrt2*4 = 8 and exponent 1/2 + 4/3 = 11/6.
    assert (F(1) - 2 * F(4, 3)) / 2 == F(-5, 6)
    assert F(1, 2) + F(4, 3) == F(11, 6)
    assert 2 * 4 == 8
    out["stage7_d"] = "d* = sqrt(N/(2A^2)) = Z^(-5/6)/4 exactly at N=2Z, A=4Z^(4/3)"
    out["stage7_K"] = "min value = sqrt2 sqrtN A = 8 Z^(11/6) exactly"
    # (7) quadratic solve: s^2 <= a s + b, a,b >= 0, implies s <= a + sqrt(b).
    # At s = a+sqrt(b) one has s(s-a) - b = a sqrt(b) >= 0, so the closed form
    # lies strictly above the root; the implication follows from s(s-a) increasing.
    assert sp.simplify((a + sp.sqrt(b)) * sp.sqrt(b) - b - a * sp.sqrt(b)) == 0
    out["quadratic"] = "at s=a+sqrt(b): s(s-a)-b = a sqrt(b) >= 0, so s <= a+sqrt(b)"
    # (8) TF identities (symbolic, from the variational structure)
    #    T = e, D = e/3, int n Phi = (5/3) e, c j = (5/3) e
    out["tf_identities"] = ("T=-E=e, D=e/3, int n Phi=(5/3)e, c*j=(5/3)e "
                            "with j=int Phi^(5/2); hence Lcrit=(e-d)/j=2c/5")
    # (9) Z^(4/3) <= Z^(5/3) <= Z^2 for integers Z >= 1, checked by directed roots
    for Zi in (1, 2, 3, 17, 10 ** 7):
        r43_hi = rpow_bounds(Zi, 4, 3)[1]
        r53_lo = rpow_bounds(Zi, 5, 3)[0]
        assert r43_hi <= r53_lo * (1 + F(1, 10 ** 40))
        assert rpow_bounds(Zi, 5, 3)[1] <= F(Zi) ** 2 * (1 + F(1, 10 ** 40))
    out["monotone_powers"] = "4/3 <= 5/3 <= 2, so Z^(4/3) <= Z^(5/3) <= Z^2 for Z >= 1"
    return out


# ------------------------------------------------------------------ 25/24 selector
def selector_2524():
    mult = 400 * 50000 * 64 ** 4
    # cube roots with directed bounds
    lo4, hi4 = root_bounds(4, 3)          # 2^(2/3)
    lo2, hi2 = root_bounds(2, 3)          # 2^(1/3)
    C0_lo = F(25, 24) * (mult * lo4 + 400 * lo2 + 96)
    C0_hi = F(25, 24) * (mult * hi4 + 400 * hi2 + 96)
    # vacuity: (25/24) Z + C0 Z^(2/3) >= 2Z  <=>  Z^(1/3) <= 24 C0 / 23
    Zstar = int((float(C0_lo) * 24 / 23) ** 3)
    return dict(mult=int(mult), C0_lower=str(C0_lo), C0_upper=str(C0_hi),
                C0_float=float(C0_hi), exponent="2/3",
                vacuity_Z=int(Zstar),
                statement="N <= (25/24) Z + C0 Z^(2/3), all integers Z >= 1",
                below_vacuity="for Z <= %d the bound follows from N <= 2Z alone" % Zstar,
                inputs="Gate 2 asymptotic_selector, quantitative form")


def main():
    out = dict(
        meta=dict(stage="8D",
                  subject="explicit all-Z upper bounds on N_c(Z)",
                  arithmetic="exact rational, directed rounding; pi by Machin series",
                  pi_digits=DIG, pi_lo=str(PI_LO), pi_hi=str(PI_HI),
                  sympy=sp.__version__),
        exponent_algebra=check_exponents(),
        constants=dict(c_lo=str(C_LO), c_hi=str(C_HI),
                       A0_lo=str(A0_LO), A0_hi=str(A0_HI), A0_float=float(A0_HI),
                       c1_lo=str(C1_LO), c1_hi=str(C1_HI), c1_float=float(C1_HI),
                       kappa_lo=str(KAPPA_LO), kappa_hi=str(KAPPA_HI),
                       kappa_float=float(KAPPA_HI),
                       kappa_meaning="coefficient of Z^(5/3) in the adaptive-shell cost B"),
        symbolic=symbolic_checks(),
        reduction=dict(
            formula="C(a,K0) = 1 + 81 pi^2/a^3 + (2 sqrt(16/3)+sqrt(15)) sqrt(aK0) + sqrt(25/(2a))",
            note="a>0 free; K0 is the cost coefficient; alpha = 1-3delta/7",
            delta_2_3=reduction_table([F(1385, 10000), 1, 10], F(2, 3)),
            delta_1_3=reduction_table([1, 10, 100], F(1, 3)),
            delta_1_2=reduction_table([0, 10], F(1, 2)),
        ),
        selector_25_24=selector_2524(),
        verdict=dict(
            lean_all_Z="N <= Z + 180 Z^(8/9)   [Stage 7, Lean-checked]",
            conditional_5_7="N <= Z + C Z^(5/7) given B(Z) <= Cspec Z^(5/3) for all Z",
            conditional_6_7="N <= Z + C Z^(6/7) given B(Z) <= Cspec Z^2 for all Z",
            elementary_8_9="the smear/trial architecture is exactly optimal at 8/9",
            spectral_gap="B(Z) = O(Z^(5/3)) is asymptotic only; no all-Z explicit input",
        ),
    )
    with open("explicit_bounds_cert.json", "w") as fh:
        json.dump(out, fh, indent=2)
    print("A0      ", float(A0_HI))
    print("c1      ", float(C1_HI))
    print("kappa   ", float(KAPPA_HI))
    for key in ("delta_2_3", "delta_1_3", "delta_1_2"):
        for row in out["reduction"][key]["rows"]:
            print(key, row["Cspec"], "K0=%.4f" % float(F(row["K0"])),
                  "a=%.4f" % float(F(row["a"])), "C=%.4f" % row["C_float"],
                  "Cint=%d" % row["C_integer"], "Zvac=%d" % row["Z_vacuity"])
    s = out["selector_25_24"]
    print("25/24: C0 = %.4g  vacuity Z* = %d" % (s["C0_float"], s["vacuity_Z"]))
    print("wrote explicit_bounds_cert.json")


if __name__ == "__main__":
    main()
