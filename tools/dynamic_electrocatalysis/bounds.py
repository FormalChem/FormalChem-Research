"""Exact analytical bounds for dynamic / pulsed electrocatalysis.

All formulas mirror the v2 design blueprint
(``project_plan_p1_dynamic_electrocatalysis_v2.md``) and the Lean definitions
in ``lean/Conjectures/ElectrocatalysisGlobalLimits/{Core,SabatierLSR}.lean``.

Conventions
-----------
* ``kp``, ``km`` are positive arrays of length ``m``: forward/reverse rate
  constants of edge ``i`` (``theta_i -> theta_{i+1}`` with indices mod ``m``).
* ``unicyclicNetFlux(kp, km)`` is the static net flux of the unicyclic
  m-step Langmuir model (Lean: ``unicyclicNetFlux``).
* The dimensionless potential is ``u = f * eta`` with ``f = F / (R T) > 0``.
* Energies are in eV and potentials in V unless noted; ``beta = 1/(kB T)``
  is a positive dimensionless-in-eV inverse temperature (set to 1 in the
  numerical witnesses, matching the blueprint).
"""

from __future__ import annotations

import math

import numpy as np
from scipy.linalg import expm
from scipy.optimize import minimize_scalar

# ---------------------------------------------------------------------------
# Physical constants and capacitive conventions (D2)
# ---------------------------------------------------------------------------

E_CHARGE = 1.602176634e-19  # C (elementary charge)
DEFAULT_SITE_DENSITY_CM2 = 1.0e15  # active sites per geometric cm^2
DEFAULT_CDL_SPECIFIC_UF_CM2 = 20.0  # microF per cm^2 (order-of-magnitude)
DEFAULT_CDL_BAND_UF_CM2 = (10.0, 40.0)  # explicit sensitivity band


def cdl_site_from_specific(cdl_uF_cm2: float = DEFAULT_CDL_SPECIFIC_UF_CM2,
                           site_density_cm2: float = DEFAULT_SITE_DENSITY_CM2) -> float:
    """Convert an areal double-layer capacitance (uF/cm^2) to F per site."""
    if cdl_uF_cm2 <= 0 or site_density_cm2 <= 0:
        raise ValueError("cdl_uF_cm2 and site_density_cm2 must be positive")
    return (cdl_uF_cm2 * 1e-6) / site_density_cm2


# ---------------------------------------------------------------------------
# Unicyclic m-step Langmuir microkinetics (Core.lean mirror)
# ---------------------------------------------------------------------------

def _log_christiansen_terms(kp: np.ndarray, km: np.ndarray) -> np.ndarray:
    """Log of every Christiansen term ``1/kp_i * prod_{r<d} km/kp``."""
    m = len(kp)
    logkp = np.log(np.asarray(kp, dtype=float))
    logkm = np.log(np.asarray(km, dtype=float))
    logs = np.empty(m * m, dtype=float)
    idx = 0
    for i in range(m):
        for j in range(m):
            d = (i - j) % m
            val = -logkp[i]
            for r in range(d):
                k = (j + r) % m
                val += logkm[k] - logkp[k]
            logs[idx] = val
            idx += 1
    return logs


def christiansen_denom(kp, km) -> float:
    """``christiansenDenom``: sum over all ordered pairs of Christiansen terms."""
    kp = np.asarray(kp, dtype=float)
    km = np.asarray(km, dtype=float)
    if kp.shape != km.shape or kp.ndim != 1 or len(kp) == 0:
        raise ValueError("kp and km must be non-empty 1-D arrays of equal length")
    if np.any(kp <= 0) or np.any(km <= 0):
        raise ValueError("all rate constants must be strictly positive")
    logs = _log_christiansen_terms(kp, km)
    mx = float(np.max(logs))
    return float(math.exp(mx) * np.sum(np.exp(logs - mx)))


def unicyclic_net_flux(kp, km) -> float:
    """``unicyclicNetFlux``: static net flux of the unicyclic m-step cycle."""
    kp = np.asarray(kp, dtype=float)
    km = np.asarray(km, dtype=float)
    if kp.shape != km.shape or kp.ndim != 1 or len(kp) == 0:
        raise ValueError("kp and km must be non-empty 1-D arrays of equal length")
    if np.any(kp <= 0) or np.any(km <= 0):
        raise ValueError("all rate constants must be strictly positive")
    log_ratio = float(np.sum(np.log(km) - np.log(kp)))
    # 1 - prod(km/kp) = -expm1(log_ratio), avoiding cancellation near zero
    numerator = -math.expm1(log_ratio)
    return float(numerator / christiansen_denom(kp, km))


def unicyclic_steady(kp, km) -> np.ndarray:
    """``unicyclicSteady``: steady-state occupancy of the unicyclic cycle."""
    kp = np.asarray(kp, dtype=float)
    km = np.asarray(km, dtype=float)
    m = len(kp)
    logs = _log_christiansen_terms(kp, km).reshape(m, m)
    # term[i, j] is christiansenTerm(i, j); weight[j] = sum_i term[i, j]
    log_w = np.empty(m)
    for j in range(m):
        col = logs[:, j]
        mx = float(np.max(col))
        log_w[j] = mx + math.log(float(np.sum(np.exp(col - mx))))
    mx = float(np.max(log_w))
    w = np.exp(log_w - mx)
    return w / np.sum(w)


def rates_from_G(G0, Ea, alpha, nu, n, beta: float, f: float, eta: float):
    """Rates of the unicyclic model from ``G0, Ea, alpha, nu, n, beta, f``.

    ``k_i^+ = nu_i exp(-beta (Ea_i + alpha_i dG_i^0)) exp(alpha_i n_i f eta)``
    ``k_i^- = nu_i exp(-beta (Ea_i - (1-alpha_i) dG_i^0)) exp(-(1-alpha_i) n_i f eta)``
    with ``dG_i^0 = G0_{i+1} - G0_i``.
    """
    G0 = np.asarray(G0, dtype=float)
    Ea = np.asarray(Ea, dtype=float)
    alpha = np.asarray(alpha, dtype=float)
    nu = np.asarray(nu, dtype=float)
    n = np.asarray(n, dtype=float)
    m = len(G0)
    dG0 = np.array([G0[(i + 1) % m] - G0[i] for i in range(m)], dtype=float)
    k0p = nu * np.exp(-beta * (Ea + alpha * dG0))
    k0m = nu * np.exp(-beta * (Ea - (1.0 - alpha) * dG0))
    kp = k0p * np.exp(alpha * n * f * eta)
    km = k0m * np.exp(-(1.0 - alpha) * n * f * eta)
    return kp, km


def rates_from_dG(dG, alpha, beta: float, u: float, nu=1.0, Ea=0.0, n=1.0):
    """Binding-energy modulated rates at fixed dimensionless potential ``u``.

    ``dG`` may be a scalar or an array over edges; ``alpha, nu, Ea, n`` may be
    scalars or arrays broadcastable to the length of ``dG``.
    """
    dG = np.asarray(dG, dtype=float)
    if dG.ndim == 0:
        alpha = np.asarray(alpha, dtype=float)
        m = alpha.shape[0] if alpha.ndim else 1
        dG = np.full(m, float(dG))
    m = len(dG)
    alpha = np.broadcast_to(np.asarray(alpha, dtype=float), (m,))
    nu = np.broadcast_to(np.asarray(nu, dtype=float), (m,))
    Ea = np.broadcast_to(np.asarray(Ea, dtype=float), (m,))
    n = np.broadcast_to(np.asarray(n, dtype=float), (m,))
    kp = nu * np.exp(-beta * (Ea + alpha * dG)) * np.exp(alpha * n * u)
    km = nu * np.exp(-beta * (Ea - (1.0 - alpha) * dG)) * np.exp(-(1.0 - alpha) * n * u)
    return kp, km


def generator_matrix(kp, km) -> np.ndarray:
    """Generator ``A`` of ``d theta / dt = A theta`` (edge i: theta_i <-> theta_{i+1})."""
    kp = np.asarray(kp, dtype=float)
    km = np.asarray(km, dtype=float)
    m = len(kp)
    A = np.zeros((m, m))
    for j in range(m):
        A[j, (j - 1) % m] += kp[(j - 1) % m]
        A[j, (j + 1) % m] += km[j]
        A[j, j] -= kp[j] + km[(j - 1) % m]
    return A


def propagate_and_integrate(A: np.ndarray, theta: np.ndarray, tau: float):
    """Return ``(exp(A tau) theta, integral_0^tau exp(A s) theta ds)``."""
    m = A.shape[0]
    B = np.zeros((2 * m, 2 * m))
    B[:m, :m] = A
    B[:m, m:] = np.eye(m)
    E = expm(B * tau)
    return E[:m, :m] @ theta, E[:m, m:] @ theta


def periodic_average_flux_square(kp1, km1, kp2, km2, delta: float, T: float) -> float:
    """Exact periodic average edge-0 flux for a two-level square wave.

    Level 1 (rates ``kp1, km1``) acts for duration ``delta * T``; level 2
    (``kp2, km2``) for ``(1 - delta) * T``.  Uses the exact monodromy matrix
    and exact integrated occupancy (no time stepping).
    """
    if not (0.0 < delta < 1.0):
        raise ValueError("delta must lie strictly between 0 and 1")
    if T <= 0:
        raise ValueError("T must be positive")
    kp1 = np.asarray(kp1, dtype=float)
    km1 = np.asarray(km1, dtype=float)
    kp2 = np.asarray(kp2, dtype=float)
    km2 = np.asarray(km2, dtype=float)
    m = len(kp1)
    A1 = generator_matrix(kp1, km1)
    A2 = generator_matrix(kp2, km2)
    t1 = delta * T
    t2 = (1.0 - delta) * T
    E1 = expm(A1 * t1)
    E2 = expm(A2 * t2)
    P = E2 @ E1
    M = np.vstack([(P - np.eye(m))[:-1], np.ones(m)])
    rhs = np.zeros(m)
    rhs[-1] = 1.0
    theta0 = np.linalg.solve(M, rhs)
    theta1, I1 = propagate_and_integrate(A1, theta0, t1)
    _, I2 = propagate_and_integrate(A2, theta1, t2)
    return float((kp1[0] * I1[0] - km1[0] * I1[1] +
                  kp2[0] * I2[0] - km2[0] * I2[1]) / T)


# ---------------------------------------------------------------------------
# Theorem U: universal dynamic envelope bound
# ---------------------------------------------------------------------------

def theorem_u_envelope_bound(kp, km) -> float:
    """Theorem U: for any periodic orbit with pointwise ``k^+(t) <= kp``,
    ``k^-(t) >= km``, the period-averaged edge flux obeys
    ``Jbar <= unicyclicNetFlux(kp, km)``.
    """
    return unicyclic_net_flux(kp, km)


def verify_theorem_u(kp, km, mu, J, tol: float = 1e-10) -> dict:
    """Numerically check the hypotheses of Theorem U for supplied ``mu, J``."""
    kp = np.asarray(kp, dtype=float)
    km = np.asarray(km, dtype=float)
    mu = np.asarray(mu, dtype=float)
    m = len(kp)
    bound = unicyclic_net_flux(kp, km)
    edges = kp * mu - km * np.roll(mu, -1)
    return {
        "m": m,
        "simplex_ok": bool(np.all(mu >= -tol) and abs(float(np.sum(mu)) - 1.0) <= tol),
        "min_edge_slack": float(np.min(edges - J)),
        "hypotheses_ok": bool(np.all(mu >= -tol) and abs(float(np.sum(mu)) - 1.0) <= tol
                              and np.all(edges >= J - tol)),
        "J": float(J),
        "envelope_bound": float(bound),
        "bound_satisfied": bool(J <= bound + tol),
    }


# ---------------------------------------------------------------------------
# Static Sabatier ceilings (equal-alpha and heterogeneous)
# ---------------------------------------------------------------------------

def sabatier_ceiling(alpha: float, eta: float, nu, Ea, beta: float = 1.0,
                     f: float = 1.0) -> float:
    """Equal-alpha global ceiling ``p.sabatierCeiling alpha eta`` (SabatierLSR.lean)."""
    nu = np.asarray(nu, dtype=float)
    Ea = np.asarray(Ea, dtype=float)
    m = len(nu)
    geom_mean_nu = math.exp(float(np.mean(np.log(nu))))
    mean_Ea = float(np.mean(Ea))
    return float((geom_mean_nu / m) * math.exp(-beta * mean_Ea) *
                 math.exp(alpha * f * eta) * (1.0 - math.exp(-f * eta)))


def _harmonic_mean(a) -> float:
    a = np.asarray(a, dtype=float)
    if np.any(a <= 0):
        raise ValueError("harmonic mean requires strictly positive entries")
    return float(1.0 / np.mean(1.0 / a))


def _het_prefactor(alpha, nu, Ea, beta: float) -> float:
    alpha = np.asarray(alpha, dtype=float)
    nu = np.asarray(nu, dtype=float)
    Ea = np.asarray(Ea, dtype=float)
    m = len(alpha)
    h = _harmonic_mean(alpha)
    w = h / (m * alpha)
    return float(math.exp(float(np.sum(w * (-np.log(w * nu) + beta * Ea)))))


def sabatier_het_global_ceiling(eta: float, alpha, nu, Ea, beta: float = 1.0,
                                f: float = 1.0) -> float:
    """Heterogeneous-alpha global ceiling ``thm1a_het_global_ceiling``."""
    alpha = np.asarray(alpha, dtype=float)
    nu = np.asarray(nu, dtype=float)
    Ea = np.asarray(Ea, dtype=float)
    m = len(alpha)
    if m < 2:
        raise ValueError("heterogeneous ceiling requires m >= 2")
    if np.any(alpha <= 0) or np.any(alpha >= 1):
        raise ValueError("heterogeneous ceiling requires 0 < alpha_i < 1")
    if eta <= 0:
        raise ValueError("eta must be positive")
    ha = _harmonic_mean(alpha)
    hca = _harmonic_mean(1.0 - alpha)
    pf = _het_prefactor(alpha, nu, Ea, beta)
    pr = _het_prefactor(1.0 - alpha, nu, Ea, beta)
    return float((1.0 - math.exp(-m * f * eta)) /
                 (pf * math.exp(-ha * f * eta) +
                  pr * math.exp(-(m - hca) * f * eta)))


def corollary1_pure_potential_bound(G0, Ea, alpha, nu, n, beta: float, f: float,
                                    eta_max: float) -> dict:
    """Corollary 1 (pure-potential pulse No-Go).

    For any periodic ``eta(t) <= eta_max`` with ``n_i = 1``, ``0 < alpha_i < 1``
    and ``eta_max > 0``, the period-averaged flux satisfies
    ``Jbar <= p.flux eta_max <=`` equal-alpha Sabatier ceiling (if all alpha
    equal) or heterogeneous harmonic ceiling (m >= 2).
    """
    if eta_max <= 0:
        raise ValueError("eta_max must be positive")
    G0 = np.asarray(G0, dtype=float)
    Ea = np.asarray(Ea, dtype=float)
    alpha = np.asarray(alpha, dtype=float)
    nu = np.asarray(nu, dtype=float)
    n = np.asarray(n, dtype=float)
    kp, km = rates_from_G(G0, Ea, alpha, nu, n, beta, f, eta_max)
    flux_eta_max = unicyclic_net_flux(kp, km)
    equal_alpha = bool(np.allclose(alpha, alpha[0], rtol=1e-12, atol=1e-14))
    ceilings = {"flux_eta_max": flux_eta_max}
    if equal_alpha:
        ceilings["sabatier_ceiling"] = sabatier_ceiling(alpha[0], eta_max, nu, Ea, beta, f)
    else:
        if len(alpha) >= 2 and np.all(alpha > 0) and np.all(alpha < 1):
            ceilings["het_global_ceiling"] = sabatier_het_global_ceiling(
                eta_max, alpha, nu, Ea, beta, f)
    return {
        "eta_max": float(eta_max),
        "equal_alpha": equal_alpha,
        "n_is_one": bool(np.allclose(n, 1.0)),
        "alpha_in_open_unit_interval": bool(np.all(alpha > 0) and np.all(alpha < 1)),
        "kp_at_eta_max": kp.tolist(),
        "km_at_eta_max": km.tolist(),
        "bound": ceilings,
        "no_go_statement": (
            "Jbar <= unicyclicNetFlux(kFwd(eta_max), kRev(eta_max)) = p.flux(eta_max); "
            "pure potential modulation with fixed G0 cannot exceed the static value "
            "at the most positive potential eta_max."
        ),
    }


# ---------------------------------------------------------------------------
# Corollary 2: Dauenhauer binding-energy modulation envelope
# ---------------------------------------------------------------------------

def binding_energy_envelope_bound(alpha, nu, Ea, beta: float, u: float,
                                  dG_min, n=1.0) -> dict:
    """General m-step Theorem U envelope for binding-energy modulation.

    ``K_i^+ = nu_i exp(-beta(Ea_i + alpha_i dG_i^min)) exp(alpha_i n_i u)``
    ``K_i^- = nu_i exp(-beta(Ea_i - (1-alpha_i) dG_i^min)) exp(-(1-alpha_i) n_i u)``
    """
    dG_min = np.asarray(dG_min, dtype=float)
    m = len(dG_min)
    alpha = np.broadcast_to(np.asarray(alpha, dtype=float), (m,))
    nu = np.broadcast_to(np.asarray(nu, dtype=float), (m,))
    Ea = np.broadcast_to(np.asarray(Ea, dtype=float), (m,))
    n = np.broadcast_to(np.asarray(n, dtype=float), (m,))
    Kp = nu * np.exp(-beta * (Ea + alpha * dG_min)) * np.exp(alpha * n * u)
    Km = nu * np.exp(-beta * (Ea - (1.0 - alpha) * dG_min)) * np.exp(-(1.0 - alpha) * n * u)
    bound = theorem_u_envelope_bound(Kp, Km)
    return {
        "envelope_bound": float(bound),
        "K_plus": Kp.tolist(),
        "K_minus": Km.tolist(),
        "dG_min": dG_min.tolist(),
    }


def two_step_lsr_closed_form_envelope(alpha: float, nu: float, Ea: float,
                                      beta: float, u: float, A_x: float,
                                      x_c: float = 0.0) -> dict:
    """Closed-form Theorem U envelope for the two-step equal-alpha LSR model.

    ``G_0 = G_2 = 0``, ``G_1(t) = x(t) in [x_c - A_x, x_c + A_x]``,
    ``dG = (x, -x)``, equal ``alpha, nu, Ea``.  Returns the general ``x_c``
    formula and (at ``x_c = 0``) the effective-potential form
    ``(A0/2)(exp(alpha(u + beta A_x)) - exp(-(1-alpha)(u + beta A_x)))``.
    """
    if not (0.0 < alpha < 1.0):
        raise ValueError("two-step closed form requires 0 < alpha < 1")
    A0 = nu * math.exp(-beta * Ea)
    s = 2.0 * beta * A_x
    p = math.exp(alpha * u)
    q = math.exp(-(1.0 - alpha) * u)
    num = A0 * (p * p * math.exp(alpha * s) -
                q * q * math.exp(-(1.0 - alpha) * s))
    den = 2.0 * (p * math.exp(alpha * s / 2.0) * math.cosh(beta * alpha * x_c) +
                 q * math.exp(-(1.0 - alpha) * s / 2.0) *
                 math.cosh(beta * (1.0 - alpha) * x_c))
    value = num / den
    u_eff = u + beta * A_x
    P = math.exp(alpha * u_eff)
    Q = math.exp(-(1.0 - alpha) * u_eff)
    effective_value = 0.5 * A0 * (P - Q)
    g_u = math.exp(alpha * u) - math.exp(-(1.0 - alpha) * u)
    g_eff = P - Q
    return {
        "value_general": float(value),
        "value_xc_zero": float(effective_value),
        "u_eff": float(u_eff),
        "max_amplification_over_static_volcano": float(g_eff / g_u) if g_u != 0 else None,
        "A0": float(A0),
        "formula": "(A0/2)*(exp(alpha*(u+beta*A_x)) - exp(-(1-alpha)*(u+beta*A_x))) at x_c=0",
    }


def two_step_lsr_static_flux(x: float, alpha: float, nu: float, Ea: float,
                             beta: float, u: float) -> float:
    """Static flux of the two-step equal-alpha LSR model at binding-energy ``x``."""
    dG = np.array([x, -x], dtype=float)
    kp, km = rates_from_dG(dG, alpha, beta, u, nu=nu, Ea=Ea)
    return unicyclic_net_flux(kp, km)


def two_step_lsr_max_static(alpha: float, nu: float, Ea: float, beta: float,
                            u: float, x_min: float, x_max: float) -> dict:
    """Maximize the static two-step LSR flux over ``x in [x_min, x_max]``.

    Note: the maximum is at ``x = 0`` only when the prefactors satisfy the
    blueprint equality condition (here trivially equal prefactors); in general
    the maximizer can be a nonzero interior point or an endpoint.
    """
    fun = lambda x: -two_step_lsr_static_flux(x, alpha, nu, Ea, beta, u)
    res = minimize_scalar(fun, bounds=(x_min, x_max), method="bounded",
                          options={"xatol": 1e-12})
    return {
        "x_star": float(res.x),
        "max_static_flux": float(-res.fun),
        "flux_at_x0": two_step_lsr_static_flux(0.0, alpha, nu, Ea, beta, u),
    }


# ---------------------------------------------------------------------------
# A2: equal-alpha fast pulse, convexity threshold
# ---------------------------------------------------------------------------

def a2_g(u, alpha: float):
    """``g(u) = exp(alpha u) - exp(-(1-alpha) u)``."""
    u = np.asarray(u, dtype=float)
    return np.exp(alpha * u) - np.exp(-(1.0 - alpha) * u)


def a2_u_c(alpha: float) -> float:
    """A2 convexity threshold ``u_c = 2 ln((1-alpha)/alpha)`` (0 < alpha < 1).

    ``g''(u) > 0`` for ``u > u_c``; ``u_c <= 0`` for ``alpha >= 1/2`` (g is
    convex on the positive half-line); ``u_c > 0`` for ``alpha < 1/2``.
    Endpoints: alpha -> 0 gives ``u_c -> +inf``; alpha -> 1 gives ``-inf``.
    """
    if not (0.0 < alpha < 1.0):
        raise ValueError("a2_u_c requires 0 < alpha < 1")
    return float(2.0 * math.log((1.0 - alpha) / alpha))


def a2_fast_limit_analysis(alpha: float, u1: float, u2: float, delta: float,
                           nu=None, Ea=None, beta: float = 1.0) -> dict:
    """A2 fast-pulse moments, effective potential and Jensen gain/loss.

    Domain: ``u(t) > 0`` (or ``u(t) >= 0`` with ``u_eff > 0``), ``0 < alpha < 1``.
    ``A_+ = delta e^{alpha u1} + (1-delta) e^{alpha u2}``,
    ``A_- = delta e^{-(1-alpha) u1} + (1-delta) e^{-(1-alpha) u2}``,
    ``u_eff = ln(A_+/A_-)``, ``Phi = A_+^{1-alpha} A_-^alpha``.

    The general ``max_{G^0} J_fast`` upper bound is ``C (A_+ - A_-)`` with
    ``C = geom_mean(nu)/m * exp(-beta mean(Ea))``.  Equality requires BOTH
    ``G_i^0`` all equal AND ``nu_i exp(-beta Ea_i)`` all equal (R-P1 Major 1).
    """
    if not (0.0 < alpha < 1.0):
        raise ValueError("A2 requires 0 < alpha < 1")
    if not (0.0 < delta < 1.0):
        raise ValueError("delta must lie strictly between 0 and 1")
    A_plus = float(delta * math.exp(alpha * u1) +
                   (1.0 - delta) * math.exp(alpha * u2))
    A_minus = float(delta * math.exp(-(1.0 - alpha) * u1) +
                    (1.0 - delta) * math.exp(-(1.0 - alpha) * u2))
    u_bar = float(delta * u1 + (1.0 - delta) * u2)
    E_g = float(delta * float(a2_g(u1, alpha)) +
                (1.0 - delta) * float(a2_g(u2, alpha)))
    g_ubar = float(a2_g(u_bar, alpha))
    u_eff = math.log(A_plus / A_minus) if A_plus > 0 and A_minus > 0 else float("nan")
    domain_ok = bool(u_eff > 0.0 and min(u1, u2) >= 0.0)
    gain_ratio = (E_g / g_ubar) if (domain_ok and g_ubar > 0.0) else None
    Phi = float((A_plus ** (1.0 - alpha)) * (A_minus ** alpha))
    if not domain_ok:
        regime = "out_of_domain"
    elif gain_ratio is not None and gain_ratio > 1.0 + 1e-12:
        regime = "gain"
    elif gain_ratio is not None and gain_ratio < 1.0 - 1e-12:
        regime = "loss"
    else:
        regime = "neutral"
    out = {
        "alpha": float(alpha),
        "u1": float(u1),
        "u2": float(u2),
        "delta": float(delta),
        "u_bar": u_bar,
        "A_plus": A_plus,
        "A_minus": A_minus,
        "u_eff": float(u_eff),
        "Phi": Phi,
        "E_g": E_g,
        "g_u_bar": g_ubar,
        "jensen_gain_ratio": float(gain_ratio) if gain_ratio is not None else None,
        "u_c": a2_u_c(alpha),
        "domain_ok": domain_ok,
        "jensen_regime": regime,
        "max_G0_upper_bound_coeff": float(A_plus - A_minus),
        "max_G0_equality_condition": (
            "G_i^0 all equal AND nu_i*exp(-beta*Ea_i) all equal (R-P1 Major 1)"
        ),
    }
    if nu is not None and Ea is not None:
        nu = np.asarray(nu, dtype=float)
        Ea = np.asarray(Ea, dtype=float)
        m = len(nu)
        C = (math.exp(float(np.mean(np.log(nu)))) / m) * math.exp(-beta * float(np.mean(Ea)))
        out["max_G0_fast_upper_bound"] = float(C * (A_plus - A_minus))
        out["prefactor_uniform"] = bool(np.allclose(nu * np.exp(-beta * Ea),
                                                    nu[0] * np.exp(-beta * Ea[0])))
    return out


# ---------------------------------------------------------------------------
# D2: electrolyzer efficiency cutoff frequency and galvanic mode
# ---------------------------------------------------------------------------

def d2_f_max(n_tot: float, J_max: float, E_thermo: float, E_cell: float,
             eps_t: float, delta_E: float, C_dl: float | None = None,
             cdl_uF_cm2: float = DEFAULT_CDL_SPECIFIC_UF_CM2,
             site_density_cm2: float = DEFAULT_SITE_DENSITY_CM2) -> dict:
    """D2 electrolyzer efficiency cutoff frequency ``f_max(eps_t)``.

    ``eps = e n_tot J E_thermo / (e n_tot J E_cell + C_dl DeltaE^2 f)``.
    For ``eps >= eps_t`` (``0 < eps_t < E_thermo/E_cell``):
    ``f <= f_max = n_tot e J_max (E_thermo/eps_t - E_cell) / (C_dl DeltaE^2)``.
    If the bracket ``E_thermo/eps_t - E_cell <= 0`` the target is infeasible
    for any positive capacitive loss.
    """
    if C_dl is None:
        C_dl = cdl_site_from_specific(cdl_uF_cm2, site_density_cm2)
    if n_tot <= 0 or J_max <= 0 or E_thermo <= 0 or delta_E <= 0 or C_dl <= 0:
        raise ValueError("n_tot, J_max, E_thermo, delta_E and C_dl must be positive")
    if not (0.0 < eps_t < 1.0):
        raise ValueError("eps_t must lie in (0, 1)")
    bracket = E_thermo / eps_t - E_cell
    if bracket <= 0.0:
        f_max = 0.0
        feasible = False
    else:
        f_max = (n_tot * E_CHARGE * J_max * bracket) / (C_dl * delta_E ** 2)
        feasible = True
    return {
        "f_max_Hz": float(f_max),
        "bracket_V": float(bracket),
        "target_achievable_with_zero_cap_loss": bool(feasible),
        "eps_max_at_zero_cap_loss": float(E_thermo / E_cell) if E_cell > 0 else None,
        "C_dl_site_F": float(C_dl),
        "formula": "n_tot*e*J_max*(E_thermo/eps_t - E_cell)/(C_dl*DeltaE^2)",
    }


def d2_f_max_galvanic(n_tot: float, J_max: float, E_thermo: float, eta_bar: float,
                      delta_E: float, C_dl: float | None = None,
                      cdl_uF_cm2: float = DEFAULT_CDL_SPECIFIC_UF_CM2,
                      site_density_cm2: float = DEFAULT_SITE_DENSITY_CM2) -> dict:
    """Galvanic / fuel-cell net-output cutoff frequency (D2b).

    ``P_out = e n_tot J (E_thermo - eta_bar) - C_dl DeltaE^2 f >= 0`` requires
    ``f <= n_tot e J_max (E_thermo - eta_bar) / (C_dl DeltaE^2)``.
    """
    if C_dl is None:
        C_dl = cdl_site_from_specific(cdl_uF_cm2, site_density_cm2)
    if n_tot <= 0 or J_max <= 0 or delta_E <= 0 or C_dl <= 0:
        raise ValueError("n_tot, J_max, delta_E and C_dl must be positive")
    bracket = E_thermo - eta_bar
    if bracket <= 0.0:
        f_max = 0.0
        feasible = False
    else:
        f_max = (n_tot * E_CHARGE * J_max * bracket) / (C_dl * delta_E ** 2)
        feasible = True
    return {
        "f_max_Hz": float(f_max),
        "bracket_V": float(bracket),
        "positive_output_achievable": bool(feasible),
        "formula": "n_tot*e*J_max*(E_thermo - eta_bar)/(C_dl*DeltaE^2)",
    }


def d2_efficiency(J: float, n_tot: float, E_thermo: float, E_cell: float,
                  delta_E: float, f: float, C_dl: float | None = None,
                  cdl_uF_cm2: float = DEFAULT_CDL_SPECIFIC_UF_CM2,
                  site_density_cm2: float = DEFAULT_SITE_DENSITY_CM2) -> dict:
    """D2 energy efficiency and capacitive power share at an operating point."""
    if C_dl is None:
        C_dl = cdl_site_from_specific(cdl_uF_cm2, site_density_cm2)
    if J <= 0 or n_tot <= 0 or delta_E <= 0 or f <= 0 or C_dl <= 0:
        raise ValueError("J, n_tot, delta_E, f and C_dl must be positive")
    P_chem = E_CHARGE * n_tot * J * E_thermo
    P_far = E_CHARGE * n_tot * J * E_cell
    P_cap = C_dl * delta_E ** 2 * f
    P_in = P_far + P_cap
    eps = P_chem / P_in if P_in > 0 else 0.0
    return {
        "epsilon": float(eps),
        "P_chem_W_per_site": float(P_chem),
        "P_faradaic_W_per_site": float(P_far),
        "P_cap_W_per_site": float(P_cap),
        "P_in_W_per_site": float(P_in),
        "capacitive_share_of_input": float(P_cap / P_in) if P_in > 0 else None,
        "capacitive_share_of_faradaic": float(P_cap / P_far) if P_far > 0 else None,
        "C_dl_site_F": float(C_dl),
    }


def d2_f_max_cdl_band(n_tot: float, J_max: float, E_thermo: float, E_cell: float,
                      eps_t: float, delta_E: float,
                      cdl_band_uF_cm2=DEFAULT_CDL_BAND_UF_CM2,
                      site_density_cm2: float = DEFAULT_SITE_DENSITY_CM2) -> dict:
    """C_dl sensitivity interval ``[f_max(C_high), f_max(C_low)]`` (f_max ~ 1/C_dl)."""
    c_low, c_high = cdl_band_uF_cm2
    hi = d2_f_max(n_tot, J_max, E_thermo, E_cell, eps_t, delta_E,
                  cdl_uF_cm2=c_low, site_density_cm2=site_density_cm2)["f_max_Hz"]
    lo = d2_f_max(n_tot, J_max, E_thermo, E_cell, eps_t, delta_E,
                  cdl_uF_cm2=c_high, site_density_cm2=site_density_cm2)["f_max_Hz"]
    return {
        "C_dl_uF_cm2_band": [float(c_low), float(c_high)],
        "f_max_Hz_band": [float(lo), float(hi)],
    }
