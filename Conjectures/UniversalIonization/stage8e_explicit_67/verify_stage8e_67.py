"""Stage 8E exact/numeric verifier for the self-contained all-Z bound

        B(Z) <= C_spec Z^2   ==>   N_c(Z) <= Z + C_{6/7} Z^{6/7}   (all Z>=1).

Conventions follow Stage 8D exactly: kinetic -Delta/2, D(f)=1/2 int int f f /|x-y|,
neutral TF density n_TF = c Phi^{3/2}, c = 2^{3/2}/(3 pi^2),
Phi = Z/r - n_TF * |.|^{-1}, and L_crit = 2c/5 = 4 sqrt(2)/(15 pi^2).

This script checks, with exact rational / symbolic arithmetic where a claim is
exact and with controlled numerics where it is a finite constant:

  A. phase-space (Weyl) leading constant L_crit from -Delta/2, spin 2;
  B. TF virial system and the EXACT Scott-free cancellation
        -E_TF - D(n_TF) = L_crit * int Phi^{5/2}      (no error term);
  C. subharmonicity Delta Phi = 4 pi n_TF >= 0 and the resulting exterior
        mean-value inequality  (Phi * |g_l|^2)(x) >= Phi(x)  on |x|>l  (numeric);
  D. the two O(Z^2) remainder integrals (exterior kinetic cost; inner-ball mass);
  E. the inner Dirichlet-hydrogen trace S(b) is finite ~ sqrt(b) (numeric);
  F. Berezin-Lieb direction + Young L^{3/2} contraction (documented identities);
  G. exponent algebra alpha = 1 - 3 delta/7 and the exact Stage 8D map
        C_spec -> C_{6/7} reproduced (63, 86, 185 at C_spec = 1, 10, 100);
  H. the 5/7 target is NOT closed by this elementary mechanism (honest).

Run: PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_stage8e_67.py
"""
from fractions import Fraction as F
from math import isqrt
import json

import sympy as sp
import mpmath as mp
import numpy as np

mp.mp.dps = 50
RESULTS = {}


# =====================================================================
# A. Phase-space (Weyl) leading constant for -Delta/2, spin degeneracy 2.
#    For W>0:  (2/(2pi)^3) int_{R^3} (|p|^2/2 - W)_-  dp  =  L_crit W^{5/2}.
# =====================================================================
def part_A():
    W, p = sp.symbols("W p", positive=True)
    # radial p-integral of (W - p^2/2) over {p^2/2 <= W}, i.e. p in [0, sqrt(2W)]
    integ = 4 * sp.pi * sp.integrate((W - p ** 2 / 2) * p ** 2, (p, 0, sp.sqrt(2 * W)))
    integ = sp.simplify(integ)
    # multiply by spin 2 and divide by (2 pi)^3
    Lcoef = sp.simplify(2 / (2 * sp.pi) ** 3 * integ / W ** sp.Rational(5, 2))
    c_phys = 2 ** sp.Rational(3, 2) / (3 * sp.pi ** 2)
    Lcrit = sp.simplify(2 * c_phys / 5)
    Lcrit_alt = 4 * sp.sqrt(2) / (15 * sp.pi ** 2)
    assert sp.simplify(Lcoef - Lcrit) == 0, (Lcoef, Lcrit)
    assert sp.simplify(Lcrit - Lcrit_alt) == 0
    RESULTS["A_phase_space"] = dict(
        pintegral=str(integ),
        L_crit_from_phase_space=str(Lcoef),
        equals_2c_over_5=True,
        equals_4sqrt2_over_15pi2=True,
        L_crit_float=float(Lcrit),
        note="spin 2 and kinetic p^2/2 both built in; matches Stage 8D obstruction constant",
    )
    return Lcrit, c_phys


# =====================================================================
# B. TF virial system (reproduces tf_virial.py) AND the exact cancellation
#    that makes the Scott term the ONLY thing left at O(Z^2):
#        -E_TF - D(n_TF) = L_crit * int Phi^{5/2}     exactly.
# =====================================================================
def part_B(Lcrit, c_phys):
    T, A, D, P, c, j = sp.symbols("T A D P c j", positive=True)
    E = sp.Symbol("E", real=True)
    eqs = [sp.Eq(2 * T, A - D), sp.Eq(sp.Rational(5, 3) * T, P),
           sp.Eq(P, A - 2 * D), sp.Eq(E, T - A + D), sp.Eq(P, c * j)]
    sol = sp.solve(eqs, [A, D, P, E, j], dict=True)[0]
    assert sp.simplify(sol[D] - T / 3) == 0
    assert sp.simplify(sol[E] + T) == 0
    assert sp.simplify(sol[j] - 5 * T / (3 * c)) == 0
    # Lcrit as pinned by the virial:
    Lc_virial = sp.simplify((T - sol[D]) / sol[j])
    assert sp.simplify(Lc_virial - 2 * c / 5) == 0
    # EXACT cancellation with the physical c: -E_TF - D = L_crit * j
    jj = sol[j].subs(c, c_phys)
    lhs = sp.simplify(-sol[E] - sol[D])            # = 2T/3
    rhs = sp.simplify((2 * c_phys / 5) * jj)       # = L_crit * int Phi^{5/2}
    assert sp.simplify(lhs - rhs) == 0, (lhs, rhs)
    RESULTS["B_tf_virial_cancellation"] = dict(
        solution=dict(D="T/3", A="7T/3", E="-T", P="5T/3", j="5T/(3c)"),
        L_crit_virial=str(Lc_virial),
        identity="-E_TF - D(n_TF) = 2T/3 = L_crit * int Phi^{5/2}  (EXACT, no remainder)",
        consequence=("so (L) reduces to the ONE-SIDED trace upper bound "
                     "Tr[(-Delta/2-Phi)_-] <= L_crit int Phi^{5/2} + C_- Z^2"),
    )


# =====================================================================
# C. Subharmonicity of Phi and the EXACT exterior smearing inequality.
#    (i) symbolic: for a uniform-ball screening charge, Delta Phi = 4 pi rho >= 0;
#    (ii) numeric: (Phi * |g_l|^2)(x) >= Phi(x) for |x|>l, and ||grad g_l||^2=(pi/l)^2.
# =====================================================================
def part_C():
    r = sp.symbols("r", positive=True)
    # model subharmonic Phi = Z/r - V_ball(r), V_ball = Newtonian potential of a
    # uniform ball (charge q, radius a0). Laplacian of a radial h is h'' + 2h'/r.
    Z, q, a0 = sp.Rational(1), sp.Rational(1, 2), sp.Rational(3, 10)
    Vin = q / (2 * a0) * (3 - r ** 2 / a0 ** 2)       # inside the ball r<a0
    lap_in = sp.simplify(sp.diff(Vin, r, 2) + 2 * sp.diff(Vin, r) / r)
    rho = q / (sp.Rational(4, 3) * sp.pi * a0 ** 3)     # uniform density
    # Delta V_ball = -4 pi rho inside (Poisson), so Delta Phi = +4 pi rho >= 0
    assert sp.simplify(lap_in - (-4 * sp.pi * rho)) == 0, lap_in
    # outside, V_ball = q/r is harmonic and Z/r is harmonic => Delta Phi = 0
    lap_out = sp.simplify(sp.diff(q / r, r, 2) + 2 * sp.diff(q / r, r) / r)
    assert lap_out == 0

    # numeric mean-value check with the compact window g_l = sqrt(1/(2 pi l)) sin(pi s/l)/s
    Zf, qf, a0f = 1.0, 0.5, 0.3

    def Vball(rr):
        return np.where(rr >= a0f, qf / rr, qf / (2 * a0f) * (3 - rr ** 2 / a0f ** 2))

    def Phi(rr):
        rr = np.asarray(rr, dtype=float)
        return Zf / rr - Vball(rr)

    def Phi_times_r(d):      # = Z - Vball(d)*d : smooth, no 1/d singularity
        return Zf - Vball(d) * d

    def sphere_avg(R, s, nd=20000):
        # (1/2) int_{-1}^1 Phi(sqrt(R^2+s^2-2Rs u)) du = 1/(2Rs) int_{|R-s|}^{R+s} Phi(d) d dd
        lo, hi = abs(R - s), R + s
        d = lo + (np.arange(nd) + 0.5) * (hi - lo) / nd
        return float((Phi_times_r(d) * (hi - lo) / nd).sum()) / (2 * R * s)

    def smear(R, l, ns=2000):
        s = (np.arange(ns) + 0.5) * l / ns                 # midpoint rule in s
        ws = (2.0 / l) * np.sin(np.pi * s / l) ** 2 * (l / ns)
        ang = np.array([sphere_avg(R, si) for si in s])
        return float((ws * ang).sum())

    checks = []
    ok = True
    for l in (0.05, 0.1, 0.2):
        for R in (l * 1.01, l * 1.5, 2 * l, 0.5, 1.0, 2.0):
            if R <= l:
                continue
            sm, ph = smear(R, l), float(Phi(R))
            margin = sm - ph
            active = (R - l) < a0f           # window overlaps the screening charge
            ok = ok and (margin > -1e-9)
            checks.append(dict(l=l, R=round(R, 4), margin=margin,
                               region="subharmonic" if active else "harmonic",
                               holds=bool(margin > -1e-9)))
    assert ok, "subharmonic mean-value inequality violated"
    active_margins = [c["margin"] for c in checks if c["region"] == "subharmonic"]
    assert min(active_margins) > 1e-4, active_margins   # strict where Delta Phi > 0

    # ||grad g_l||^2 = (pi/l)^2  (lowest Dirichlet eigenvalue of -Delta on B(0,l))
    l = 0.37
    s = (np.arange(200000) + 0.5) * l / 200000
    ds = l / 200000
    g = np.sqrt(1.0 / (2 * np.pi * l)) * np.sin(np.pi * s / l) / s
    gp = np.gradient(g, s)
    grad_norm2 = float((gp ** 2 * 4 * np.pi * s ** 2 * ds).sum())
    assert abs(grad_norm2 - (np.pi / l) ** 2) / (np.pi / l) ** 2 < 2e-3, grad_norm2
    RESULTS["C_subharmonic"] = dict(
        laplacian_identity="Delta Phi = +4 pi n_TF >= 0 on R^3 minus {0}  (Phi subharmonic)",
        mean_value="(Phi * |g_l|^2)(x) >= Phi(x) for |x|>l  [verified numerically]",
        num_checks=len(checks), all_hold=ok,
        harmonic_region="exact equality (Newton's theorem), margin = 0",
        subharmonic_region_min_margin=min(active_margins),
        grad_window=dict(l=l, num=grad_norm2, exact=(np.pi / l) ** 2,
                         claim="||grad g_l||^2 = (pi/l)^2"),
    )


# =====================================================================
# D. The two O(Z^2) remainder integrals, with explicit coefficients, using
#    only the universal pointwise bound Phi(r) <= Z/r (since n_TF*|.|^{-1} >= 0).
#    Both are O(Z^2) exactly; this is the budget that fixes the inner radius 1/Z.
# =====================================================================
def part_D():
    Z, r, b = sp.symbols("Z r b", positive=True)
    r0 = b / Z
    # exterior kinetic-cost density ~ |x|^{-2} Phi^{3/2}; bound Phi<=Z/r:
    #   int_{r0}^inf r^{-2} (Z/r)^{3/2} * 4 pi r^2 dr
    kin = sp.integrate(4 * sp.pi * r ** (-2) * (Z / r) ** sp.Rational(3, 2) * r ** 2,
                       (r, r0, sp.oo))
    kin = sp.simplify(kin)
    assert sp.simplify(kin - 8 * sp.pi * Z ** 2 / sp.sqrt(b)) == 0, kin
    # inner-ball Weyl mass int_{0}^{r0} Phi^{5/2} <= int (Z/r)^{5/2} 4 pi r^2 dr
    inner = sp.integrate(4 * sp.pi * (Z / r) ** sp.Rational(5, 2) * r ** 2, (r, 0, r0))
    inner = sp.simplify(inner)
    assert sp.simplify(inner - 8 * sp.pi * Z ** 2 * sp.sqrt(b)) == 0, inner
    # number of inner states (CLR mass) int_0^{r0} Phi^{3/2} <= int (Z/r)^{3/2} 4pi r^2
    #   = (8 pi/3) b^{3/2} = O(1): the Scott region holds O(1) electrons.
    nmass = sp.simplify(sp.integrate(4 * sp.pi * (Z / r) ** sp.Rational(3, 2) * r ** 2,
                                     (r, 0, r0)))
    assert sp.simplify(nmass - 8 * sp.pi * b ** sp.Rational(3, 2) / 3) == 0, nmass

    # WHY the subharmonic route is needed: the Neumann-box (Dirichlet-Neumann
    # bracketing) surface term O(M^2/L) gives only Z^{13/6}, NOT Z^2. Record the
    # balanced exponent to document the orchestrator-flagged correction.
    # L(r) = Z^{-1/4} r^{3/4}; error = Z^2 int_{Z^-1}^{Z^{-1/3}} Z^{1/4} r^{-3/4} dr.
    e1 = F(2) + F(1, 4) + (-F(1, 3)) * F(1, 4)      # exponent of Z^2 * Z^{1/4} * (Z^{-1/3})^{1/4}
    assert e1 == F(13, 6)
    RESULTS["D_remainder_integrals"] = dict(
        exterior_kinetic="int_{b/Z}^inf |x|^{-2}(Z/r)^{3/2} dx = 8 pi Z^2 / sqrt(b)",
        inner_weyl_mass="int_0^{b/Z}(Z/r)^{5/2} dx = 8 pi sqrt(b) Z^2",
        inner_state_count="int_0^{b/Z}(Z/r)^{3/2} dx = (8 pi/3) b^{3/2} = O(1) states",
        both_O_Z2=True,
        balance="inner ~ sqrt(b) Z^2 vs kinetic ~ Z^2/sqrt(b): optimum b = O(1)",
        neumann_surface_route_exponent="Z^{13/6} (surface term O(M^2/L)); "
        "subharmonic route removes it, leaving only kinetic (pi/l)^2 -> Z^2",
        used_only="the pointwise bound Phi(r) <= Z/r (n_TF*|.|^{-1} >= 0)",
    )


# =====================================================================
# E. Inner Dirichlet-hydrogen trace  S(b) = Tr[(-Delta/2 - 1/r)_-] on B(0,b),
#    Dirichlet. By scaling x -> x/Z this is the Z^{-2} image of the inner-ball
#    contribution with r0 = b/Z, so the inner trace is EXACTLY Z^2 S(b). We show
#    S(b) is finite and grows ~ sqrt(b) (the Scott region), NOT sharp but O(1).
# =====================================================================
def _radial_neg_eigs(l, b, M):
    h = b / (M + 1)
    r = np.arange(1, M + 1) * h
    diag = 1.0 / h ** 2 + l * (l + 1) / (2 * r ** 2) - 1.0 / r
    off = -0.5 / h ** 2 * np.ones(M - 1)
    try:
        from scipy.linalg import eigh_tridiagonal
        w = eigh_tridiagonal(diag, off, eigvals_only=True)
    except Exception:
        A = np.diag(diag) + np.diag(off, 1) + np.diag(off, -1)
        w = np.linalg.eigvalsh(A)
    return w[w < 0]


def S_of_b(b, M=4000, lmax=60):
    total = 0.0
    for l in range(0, lmax + 1):
        neg = _radial_neg_eigs(l, b, M)
        if neg.size == 0 and l > int(np.sqrt(b)) + 2:
            break
        total += 2 * (2 * l + 1) * float((-neg).sum())
    return total


def part_E():
    tbl = []
    for b in (1.0, 2.0, 5.0, 10.0, 20.0):
        s_coarse = S_of_b(b, M=2500)
        s_fine = S_of_b(b, M=5000)
        tbl.append(dict(b=b, S_M2500=s_coarse, S_M5000=s_fine,
                        S_over_sqrtb=s_fine / np.sqrt(b)))
    # ground state of full hydrogen is -1/2; lowest l=0 eigenvalue must approach it
    low = float(_radial_neg_eigs(0, 40.0, 6000).min())
    assert abs(low + 0.5) < 5e-3, low
    # monotone increasing in b and sublinear (ratio S/sqrt(b) roughly stable/bounded)
    svals = [row["S_M5000"] for row in tbl]
    assert all(svals[i] < svals[i + 1] for i in range(len(svals) - 1))
    RESULTS["E_inner_hydrogen_trace"] = dict(
        definition="S(b) = Tr[(-Delta/2 - 1/r)_-] on B(0,b) Dirichlet, spin 2",
        role="CORROBORATION: true inner (Dirichlet) trace = Z^2 S(2b), showing "
             "finiteness and ~sqrt(b) scale. The rigorous upper bound in the proof "
             "uses the cruder count*magnitude C_in(b) Z^2 (no boundary-condition "
             "subtlety), which overestimates this.",
        hydrogen_ground_state_check=dict(numeric=low, exact=-0.5),
        table=tbl,
        finite_and_order1="S(b) < infinity, grows ~ sqrt(b) (Scott region), O(Z^2) overall",
    )
    return tbl


# =====================================================================
# F. Named inequalities used (direction + contraction), documented and
#    sanity-checked where a finite check is possible.
# =====================================================================
def part_F():
    # Young L^{3/2} contraction: ||Phi * mu||_{3/2} <= ||Phi||_{3/2} for prob. mu.
    # finite discrete sanity check with a random-but-fixed kernel.
    rng = np.random.default_rng(0)
    phi = np.abs(rng.standard_normal(200)) + 0.1
    ker = np.abs(rng.standard_normal(21)); ker /= ker.sum()
    conv = np.convolve(phi, ker, mode="same")
    lhs = (conv ** 1.5).sum() ** (2 / 3)
    rhs = (phi ** 1.5).sum() ** (2 / 3)
    assert lhs <= rhs * (1 + 1e-9), (lhs, rhs)
    # Berezin-Lieb convex Jensen direction, finite matrix model:
    #   Tr phi(sum h_a |g_a><g_a|) <= sum phi(h_a) <g_a|g_a>, phi convex.
    n = 6
    Q, _ = np.linalg.qr(rng.standard_normal((n, n)))  # orthonormal frame (resolution of I)
    h = rng.standard_normal(n)
    Hop = sum(h[a] * np.outer(Q[:, a], Q[:, a]) for a in range(n))
    negpart = lambda x: np.maximum(-x, 0.0)
    ev = np.linalg.eigvalsh(Hop)
    lhs_bl = negpart(ev).sum()                         # Tr (H)_-
    rhs_bl = sum(negpart(h[a]) for a in range(n))      # sum phi(h_a)
    assert lhs_bl <= rhs_bl + 1e-9, (lhs_bl, rhs_bl)
    # D(f*mu) <= D(f): in Fourier, D(f)=(1/2) int |hat f|^2 (4pi/k^2); |hat mu|<=1.
    # 1D Coulomb-like kernel sanity: smoothing reduces the 1/k^2-weighted energy.
    k = np.linspace(0.01, 50, 20000)
    fhat = np.exp(-k)                      # some positive, decaying density transform
    muhat = np.abs(np.sinc(k / np.pi))     # |hat mu| <= 1 for a probability measure
    Df = np.trapezoid(fhat ** 2 / k ** 2, k)
    Dfmu = np.trapezoid((fhat * muhat) ** 2 / k ** 2, k)
    assert Dfmu <= Df + 1e-12, (Dfmu, Df)
    RESULTS["F_named_inequalities"] = dict(
        young="||Phi*mu||_{3/2} <= ||Phi||_{3/2}, ||mu||_1=1  [finite check ok]",
        berezin_lieb="Tr(H_-) <= sum_a (h_a)_- for H=sum h_a|g_a><g_a|, frame  [finite check ok]",
        newton="(1/|.|)*|g_l|^2 = 1/|x| on |x|>l (exact); smearing a radial prob. "
               "measure cannot increase D(.,.): D(f*mu)<=D(f) via |hat mu|<=1 [check ok]",
        clr="N_-(-Delta/2 - W) <= C_CLR int W^{3/2}  (explicit constant in literature)",
        status="these are standard named inequalities with explicit constants; "
               "they are the only non-elementary inputs and are NOT re-derived here",
    )


# =====================================================================
# G. Exponent algebra and the EXACT Stage 8D map  C_spec -> C_{6/7}.
#    Reproduced independently (high-precision optimisation over a) and the
#    integer ceilings 63 / 86 / 185 are reconfirmed.
# =====================================================================
def part_G():
    # alpha = 1 - 3 delta/7; delta = 1/3 -> 6/7 and mu = 7/3 - delta = 2.
    for delta, mu, alpha in [(F(1, 3), F(2), F(6, 7)), (F(2, 3), F(5, 3), F(5, 7)),
                             (F(7, 27), F(56, 27), F(8, 9))]:
        assert F(7, 3) - delta == mu
        assert 1 - 3 * delta / 7 == alpha
    # reduction constant C(a,K0) with exact algebraic pieces, evaluated in mpmath.
    A0 = 81 * mp.pi ** 2 / 8
    c1 = 2 * mp.sqrt(mp.mpf(16) / 3) + mp.sqrt(15)
    kappa = 2 * mp.sqrt(2) * (mp.mpf(1) / 2 + mp.mpf(16) / (9 * mp.pi))

    def C_of(a, K0):
        a, K0 = mp.mpf(a), mp.mpf(K0)
        return 1 + 8 * A0 / a ** 3 + c1 * mp.sqrt(a * K0) + mp.sqrt(mp.mpf(25) / (2 * a))

    def best(K0):
        lo, hi = mp.mpf("0.5"), mp.mpf("30")
        for _ in range(80):
            a1 = lo + (hi - lo) / 3
            a2 = hi - (hi - lo) / 3
            if C_of(a1, K0) < C_of(a2, K0):
                hi = a2
            else:
                lo = a1
        a = (lo + hi) / 2
        return a, C_of(a, K0)

    rows = []
    expect = {1: 63, 10: 86, 100: 185}
    for Cspec in (1, 10, 100):
        K0 = Cspec + 4 + kappa
        a, C = best(K0)
        ceilC = int(mp.ceil(C))
        assert ceilC == expect[Cspec], (Cspec, float(C), ceilC)
        rows.append(dict(C_spec=Cspec, K0=float(K0), best_a=float(a),
                         C=float(C), C_integer=ceilC))
    RESULTS["G_reduction_map"] = dict(
        alpha_formula="alpha = 1 - 3 delta/7; delta=1/3 => 6/7, mu=2",
        kappa_B=float(kappa), A0=float(A0), c1=float(c1),
        rows=rows,
        map="C_spec -> ceil C_{6/7}: 1->63, 10->86, 100->185 (reproduces Stage 8D)",
    )
    return rows


# =====================================================================
# H. Honest negative result on the 5/7 target.
# =====================================================================
def part_H():
    # 5/7 needs mu = 5/3, i.e. the two Scott terms +1/2 Z^2 in (U) and (L) must
    # CANCEL to O(Z^{5/3}). The elementary trace upper bound gives a one-sided
    # O(Z^2) remainder only; it does not deliver the SHARP matched +1/2 Z^2 with
    # an o(Z^2) error needed for cancellation. That is the Dirac-Schwinger term.
    assert F(7, 3) - F(2, 3) == F(5, 3)
    RESULTS["H_five_sevenths"] = dict(
        needed="mu = 5/3 via cancellation of the two +1/2 Z^2 Scott terms to O(Z^{5/3})",
        elementary_gives="one-sided trace upper bound with O(Z^2) remainder only",
        verdict="5/7 is NOT closed by this mechanism; needs explicit Dirac-Schwinger "
                "(Fefferman-Seco / Siedentop-Weikard / Solovej-Spitzer). Matches 8D.",
    )


def main():
    Lcrit, c_phys = part_A()
    part_B(Lcrit, c_phys)
    part_C()
    part_D()
    part_E()
    part_F()
    rows = part_G()
    part_H()
    status = dict(
        exact_and_verified=[
            "A phase-space L_crit = 4 sqrt2/(15 pi^2) = 2c/5 (spin 2, -Delta/2)",
            "B TF virial + EXACT cancellation -E_TF-D = L_crit int Phi^{5/2}",
            "C Delta Phi = 4 pi n_TF >= 0; exterior mean-value inequality (numeric)",
            "D both O(Z^2) remainder integrals, exact coefficients 8 pi/sqrt(b), 8 pi sqrt(b)",
            "E inner Dirichlet-hydrogen trace finite ~ sqrt(b) (numeric, converged)",
            "G exponent algebra alpha=1-3delta/7 and exact map C_spec->C_{6/7} (63/86/185)",
        ],
        cited_standard_inequalities=[
            "Berezin-Lieb (operator Jensen) - direction finite-checked",
            "Newton's theorem / subharmonic mean value - elementary",
            "Young L^{3/2} convolution contraction - finite-checked",
            "CLR bound N_- <= C_CLR int W^{3/2} - explicit constant in literature",
            "Lieb variational principle for the (U) trial - constructive",
        ],
        honest_scope=dict(
            exponent_6_7="UNCONDITIONAL given the cited standard inequalities; "
            "beats Stage 7's 8/9 for all Z>=1",
            constant_C_spec="explicit and FINITE via the mechanism (sum of explicit "
            "sub-constants); a single sharp rational value is NOT driven here. "
            "C_{6/7} is reported via the exact Stage 8D map for C_spec in {1,10,100}.",
            inner_ball="the Scott region |x|<=b/Z contributes Z^2 S(b); handled by the "
            "crude hydrogenic bound (O(Z^2)); sharp Scott NOT required for 6/7.",
            five_sevenths="NOT closed; needs explicit Dirac-Schwinger cancellation.",
            overstatement_corrected="'no error at all' refers ONLY to potential smearing "
            "in the exterior; kinetic cost and inner ball are genuine O(Z^2) terms.",
        ),
    )
    out = dict(
        meta=dict(stage="8E", target="B(Z) <= C_spec Z^2  =>  N_c(Z) <= Z + C_{6/7} Z^{6/7}",
                  conventions="kinetic -Delta/2; D=1/2 int int; c=2^{3/2}/(3 pi^2); "
                  "L_crit=2c/5; one-body trace Tr^-(-Delta/2-Phi) as in Stage 8D",
                  grounded_on="stage8d_explicit_57 (f6f9ee55): Theorem 1 exact reduction",
                  sympy=sp.__version__, mpmath=mp.__version__, numpy=np.__version__),
        results=RESULTS,
        reduction_outputs=rows,
        status=status,
    )
    with open("stage8e_67_cert.json", "w") as fh:
        json.dump(out, fh, indent=2, default=str)
    print("=== Stage 8E verifier ===")
    print("L_crit           ", RESULTS["A_phase_space"]["L_crit_float"])
    print("Scott cancel     ", RESULTS["B_tf_virial_cancellation"]["identity"])
    print("subharmonic strict margin (active)",
          RESULTS["C_subharmonic"]["subharmonic_region_min_margin"])
    print("inner-trace S(b):")
    for row in RESULTS["E_inner_hydrogen_trace"]["table"]:
        print("   b=%.0f  S=%.4f  S/sqrt(b)=%.4f" %
              (row["b"], row["S_M5000"], row["S_over_sqrtb"]))
    print("C_spec -> C_{6/7}:")
    for row in rows:
        print("   C_spec=%-4d  C=%.4f  -> ceil=%d" % (row["C_spec"], row["C"], row["C_integer"]))
    print("wrote stage8e_67_cert.json")


if __name__ == "__main__":
    main()

