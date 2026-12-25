"""Synthetic ground-truth mechanism models for landmark validation.

All datasets produced here are explicitly labelled ``synthetic_ground_truth``.
They are NOT experimental data.

Models
------
1. ``ideal_unicyclic_transport``: reversible m-step ideal single cycle with
   q reactants (exponential-family flux, including reverse reactions) coupled
   to first-order multi-species Nernst boundary layers and an uncompensated
   series resistance R_u.  Theorem A3 guarantees d alpha_app/dE <= 0.
2. ``frumkin_single_cycle``: chemlib quasi-equilibrium FrumkinParams model
   (current j = k theta exp(gamma g theta), alpha_app = R_g(theta)) with
   repulsive (g > 0, negative curvature) or attractive (g = -Gamma < 0,
   positive curvature above the exact QE threshold).
3. ``parallel_two_path``: two independent ideal exponential Tafel paths with
   different effective transfer coefficients (120 mV/dec and 40 mV/dec),
   cycle rank 2, g = 0.  Positive curvature from parallel-path variance.
4. ``zero_electron_chemical_step``: unicyclic two-step model with n = (1, 0)
   (blueprint M4 counterexample); the early-onset plateau yields p_k/alpha_app
   outside any all-electrochemical unicyclic stoichiometric cone.
5. ``zero_curvature_boundary``: single-step boundary model with zero true
   curvature and reaction order p = 1 = 2 * 0.5 lying exactly on the C1 cone
   upper boundary (used for false-positive control checks).
"""
from __future__ import annotations

import math

import numpy as np
from scipy.optimize import brentq

try:
    from .estimator import F_CONST, R_CONST, tafel_f
except Exception:  # pragma: no cover
    F_CONST = 96485.33212
    R_CONST = 8.314462618

    def tafel_f(T_K: float) -> float:
        return F_CONST / (R_CONST * T_K)


# ---------------------------------------------------------------------------
# Exponential-family unicyclic cycle helpers (versus blueprint A3)
# ---------------------------------------------------------------------------

def build_terms(m: int, q: int, n: np.ndarray, alpha: np.ndarray,
                stoich: np.ndarray):
    """Return X[i,j] and Y[i,j,k] for the reversible unicyclic exponential family."""
    X = np.zeros((m, m))
    Y = np.zeros((m, m, q))
    for i in range(m):
        for j in range(m):
            d = (i - j) % m
            cum_n = sum(n[(j + r) % m] for r in range(d))
            X[i, j] = alpha[i] * n[i] + cum_n
            for k in range(q):
                Y[i, j, k] = stoich[i, k] + sum(
                    stoich[(j + r) % m, k] for r in range(d)
                )
    return X, Y


def _logsumexp(a: np.ndarray) -> float:
    m = float(np.max(a))
    return m + math.log(float(np.sum(np.exp(a - m))))


def _softmax(a: np.ndarray) -> np.ndarray:
    e = np.exp(a - np.max(a))
    return e / np.sum(e)


def G_value_grad_hess(z: np.ndarray, L0: np.ndarray, Xf: np.ndarray,
                      Y: np.ndarray, a: np.ndarray):
    """G(z) = ln(1 - e^{-u}) - ln Z, z = (eta, sigma_1..sigma_q)."""
    q = Y.shape[2]
    eta = float(z[0])
    sigma = np.asarray(z[1:], dtype=float)
    u = float(a[0] * eta + np.dot(a[1:], sigma))
    if u <= 0.0:
        return None
    E = L0 - eta * Xf - np.tensordot(Y, sigma, axes=([2], [0]))
    Zlog = _logsumexp(E)
    G = math.log1p(-math.exp(-u)) - Zlog
    w = _softmax(E)
    hp = 1.0 / math.expm1(u)
    M = np.concatenate([Xf[..., None], Y], axis=2).reshape(-1, 1 + q)
    wf = w.reshape(-1)
    EwM = wf @ M
    grad = hp * a + EwM
    cov = (M * wf[:, None]).T @ M - np.outer(EwM, EwM)
    hess = -(math.exp(u) / math.expm1(u) ** 2) * np.outer(a, a) - cov
    return G, grad, hess, w, u


def solve_coupled(eta: float, sigma_b: np.ndarray, jL: np.ndarray,
                  L0: np.ndarray, Xf: np.ndarray, Y: np.ndarray, a: np.ndarray):
    """Solve ln j = G(eta, sigma_b + ln(1 - j/jL)) on the physical branch u > 0."""
    jL = np.asarray(jL, dtype=float)
    jLmin = float(np.min(jL))

    def u_of_j(j: float) -> float:
        s = j / jL
        if np.any(s >= 1.0):
            return -np.inf
        return float(a[0] * eta + np.dot(a[1:], sigma_b + np.log1p(-s)))

    if u_of_j(0.0) <= 0.0:
        return None
    hi = jLmin * (1.0 - 1e-12)
    if u_of_j(hi) > 0.0:
        return None
    j_u = brentq(u_of_j, 0.0, hi, xtol=1e-15, rtol=1e-15, maxiter=200)
    upper = j_u * (1.0 - 1e-10)

    def F(j: float) -> float:
        s = j / jL
        sigma = sigma_b + np.log1p(-s)
        out = G_value_grad_hess(np.concatenate([[eta], sigma]), L0, Xf, Y, a)
        if out is None:
            return np.inf
        return math.log(j) - out[0]

    if not (F(1e-300) < 0.0 < F(upper)):
        return None
    j = brentq(F, 1e-300, upper, xtol=1e-15, rtol=1e-13, maxiter=200)
    s = j / jL
    sigma_s = sigma_b + np.log1p(-s)
    out = G_value_grad_hess(np.concatenate([[eta], sigma_s]), L0, Xf, Y, a)
    if out is None:
        return None
    G, grad, hess, w, u = out
    b = grad[1:]
    r = s / (1.0 - s)
    D = 1.0 + float(np.dot(b, r))
    if D <= 0.0:
        return None
    g = grad[0] / D
    v = np.concatenate([[1.0], -g * r])
    quad = float(v @ hess @ v)
    sum_brr = float(np.sum(b * r * (1.0 + r)))
    gprime = (quad - g ** 2 * sum_brr) / D
    return {
        "j": j, "sigma": sigma_s, "G": G, "grad": grad, "hess": hess, "w": w,
        "u": float(u), "b": b, "r": r, "D": D, "g": float(g),
        "gprime": float(gprime), "max_hess_eig": float(np.max(np.linalg.eigvalsh(hess))),
    }


# ---------------------------------------------------------------------------
# Scenario 1: ideal 3-step single cycle + multi-species Nernst transport + R_u
# ---------------------------------------------------------------------------

def ideal_unicyclic_parameters(T_K: float = 298.15) -> dict:
    """Deterministic three-step, two-reactant ideal cycle used for scenario 1."""
    f = tafel_f(T_K)
    m, q = 3, 2
    n = np.array([1.0, 1.0, 1.0])
    alpha = np.array([0.42, 0.58, 0.50])
    stoich = np.array([[1.0, 0.0], [0.0, 1.0], [1.0, 1.0]])
    L0 = np.array([[0.15, -0.25, 0.10],
                   [-0.10, 0.20, -0.30],
                   [0.25, -0.15, 0.05]])
    X, Y = build_terms(m, q, n, alpha, stoich)
    Xf = f * X
    n_tot = float(np.sum(n))
    N = np.sum(stoich, axis=0)
    a = np.concatenate([[n_tot * f], N])
    return {
        "T_K": T_K, "f": f, "m": m, "q": q, "n": n, "alpha": alpha,
        "stoich": stoich, "L0": L0, "X": X, "Y": Y, "Xf": Xf, "a": a,
        "sigma_b": np.array([0.0, 0.0]),
        # j_model units are scaled by j_scale_A_cm2 to A/cm^2
        "jL_model": np.array([2.6, 4.2]),
        "j_scale_A_cm2": 0.008,
    }


def ideal_unicyclic_transport(
    n_points: int = 320,
    noise_rel: float = 0.0,
    rng: np.random.Generator | None = None,
    T_K: float = 298.15,
    R_u: float = 4.0,
    eta_range: tuple[float, float] = (0.012, 0.08),
) -> dict:
    """Generate synthetic scenario 1 data (synthetic_ground_truth)."""
    p = ideal_unicyclic_parameters(T_K)
    eta_grid = np.linspace(eta_range[0], eta_range[1], n_points)
    js = []
    jL_model = p["jL_model"]
    scale = p["j_scale_A_cm2"]
    valid_eta = []
    for eta in eta_grid:
        sol = solve_coupled(float(eta), p["sigma_b"], jL_model, p["L0"],
                            p["Xf"], p["Y"], p["a"])
        if sol is None or sol["u"] <= 1e-6:
            continue
        valid_eta.append(float(eta))
        js.append(sol["j"])
    if len(js) < n_points // 2:
        raise RuntimeError("failed to generate enough ideal unicyclic points")
    eta = np.array(valid_eta)
    j_model = np.array(js)
    j_A = j_model * scale  # A/cm^2
    j_mA = j_A * 1000.0
    # uncompensated series resistance: E_meas = eta + R_u * j
    E_meas = eta + R_u * j_A
    jL_mA = jL_model * scale * 1000.0
    j_sigma = noise_rel * j_mA
    if noise_rel > 0.0:
        if rng is None:
            rng = np.random.default_rng(20261222)
        ln_noise = rng.normal(0.0, noise_rel, size=j_mA.size)
        j_obs = j_mA * np.exp(ln_noise)
    else:
        j_obs = j_mA.copy()
    return {
        "label": "synthetic_ground_truth",
        "scenario": "ideal_unicyclic_transport",
        "E_V": E_meas,
        "j_mA_cm2": j_obs,
        "j_err_mA_cm2": j_sigma if noise_rel > 0.0 else None,
        "eta_V": eta,
        "j_true_mA_cm2": j_mA,
        "meta": {
            "T_K": T_K,
            "R_u": R_u,
            "j_L": [float(v) for v in jL_mA],
            "assumptions": {"branch": "anodic"},
            "data_type": "synthetic_ground_truth",
            "model": "ideal 3-step reversible single cycle, 2 reactants, first-order Nernst transport, uncompensated R_u",
        },
        "truth": {
            "expected": "consistent",
            "expected_families": {
                "ideal_unicyclic_plus_first_order_mass_transport": "consistent",
                "frumkin_repulsive_single_cycle": "consistent",
                "frumkin_attractive_single_cycle": "consistent",
            },
        },
    }


# ---------------------------------------------------------------------------
# Scenario 2/3: quasi-equilibrium Frumkin single cycle
# ---------------------------------------------------------------------------

def frumkin_theta(eta: float, g: float, ln_cK0: float, f: float) -> float:
    """Solve logit(theta) + g theta = ln(c K0) + f eta (QE FrumkinParams)."""
    rhs = ln_cK0 + f * eta

    def phi(th: float) -> float:
        return math.log(th / (1.0 - th)) + g * th - rhs

    return float(brentq(phi, 1e-14, 1.0 - 1e-14, xtol=1e-14, rtol=1e-14, maxiter=200))


def frumkin_current_and_alpha(eta: np.ndarray, g: float, gamma: float,
                              ln_cK0: float, k_scale: float, T_K: float = 298.15):
    """QE Frumkin EC current j = k theta exp(gamma g theta); alpha_app = R_g(theta)."""
    f = tafel_f(T_K)
    thetas = np.array([frumkin_theta(float(e), g, ln_cK0, f) for e in eta])
    j = k_scale * thetas * np.exp(gamma * g * thetas)
    D = 1.0 + g * thetas * (1.0 - thetas)
    Rg = ((1.0 - thetas) + gamma * g * thetas * (1.0 - thetas)) / D
    return j, thetas, Rg


def frumkin_single_cycle(
    g: float,
    gamma: float = 0.5,
    n_points: int = 300,
    noise_rel: float = 0.0,
    rng: np.random.Generator | None = None,
    T_K: float = 298.15,
    ln_cK0: float = -1.8,
    k_scale: float = 8.0,
    eta_range: tuple[float, float] | None = None,
) -> dict:
    """Generate synthetic scenario 2 (g > 0) or 3 (g < 0) data."""
    if eta_range is None:
        if g > 0:
            eta_range = (-0.02, 0.16)
        else:
            eta_range = (-0.025, 0.06)
    eta = np.linspace(eta_range[0], eta_range[1], n_points)
    j_true, theta, Rg = frumkin_current_and_alpha(eta, g, gamma, ln_cK0, k_scale, T_K)
    j_sigma = noise_rel * j_true
    if noise_rel > 0.0:
        if rng is None:
            rng = np.random.default_rng(20261223)
        j_obs = j_true * np.exp(rng.normal(0.0, noise_rel, size=j_true.size))
    else:
        j_obs = j_true.copy()
    label = "frumkin_repulsive" if g > 0 else "frumkin_attractive"
    expected = "consistent" if g > 0 else "falsified_ideal_requires_interaction"
    return {
        "label": "synthetic_ground_truth",
        "scenario": label,
        "E_V": eta.copy(),
        "j_mA_cm2": j_obs,
        "j_err_mA_cm2": j_sigma if noise_rel > 0.0 else None,
        "eta_V": eta,
        "j_true_mA_cm2": j_true,
        "theta": theta,
        "alpha_true": Rg,
        "g_true": g,
        "gamma_true": gamma,
        "meta": {
            "T_K": T_K,
            "R_u": 0.0,
            "j_L": 100.0,
            "assumptions": {"branch": "anodic"},
            "data_type": "synthetic_ground_truth",
            "model": f"QE FrumkinParams single cycle, g={g}, gamma={gamma}, j=k*theta*exp(gamma*g*theta)",
        },
        "truth": {
            "expected": expected,
            "g_true": g,
            "gamma_true": gamma,
            "expected_families": (
                {
                    "ideal_unicyclic_plus_first_order_mass_transport": "consistent",
                    "frumkin_repulsive_single_cycle": "consistent",
                    "frumkin_attractive_single_cycle": "consistent",
                }
                if g > 0
                else {
                    "ideal_unicyclic_plus_first_order_mass_transport": "falsified",
                    "frumkin_repulsive_single_cycle": "falsified",
                    "frumkin_attractive_single_cycle": "requires_interaction_at_least",
                    "gamma_lower_bound_le_true": True,
                }
            ),
        },
    }


# ---------------------------------------------------------------------------
# Scenario 4: parallel two-path (cycle rank 2, g = 0, slope switching)
# ---------------------------------------------------------------------------

def parallel_two_path(
    n_points: int = 300,
    noise_rel: float = 0.0,
    rng: np.random.Generator | None = None,
    T_K: float = 298.15,
    eta_range: tuple[float, float] = (0.09, 0.205),
) -> dict:
    """Two independent Tafel paths: 120 mV/dec (n=1, alpha=0.5) and 40 mV/dec (n=2, alpha=0.75)."""
    f = tafel_f(T_K)
    eta = np.linspace(eta_range[0], eta_range[1], n_points)
    alpha_A, n_A = 0.5, 1.0
    alpha_B, n_B = 0.75, 2.0
    # crossover near eta = 0.15 V
    k_A = 1.0e-3  # mA/cm^2
    k_B = k_A * math.exp((alpha_A * n_A - alpha_B * n_B) * f * 0.15) \
        * (1.0 - math.exp(-n_A * f * 0.15)) / (1.0 - math.exp(-n_B * f * 0.15))
    J_A = k_A * np.exp(alpha_A * n_A * f * eta) * (1.0 - np.exp(-n_A * f * eta))
    J_B = k_B * np.exp(alpha_B * n_B * f * eta) * (1.0 - np.exp(-n_B * f * eta))
    j_true = J_A + J_B
    j_sigma = noise_rel * j_true
    if noise_rel > 0.0:
        if rng is None:
            rng = np.random.default_rng(20261224)
        j_obs = j_true * np.exp(rng.normal(0.0, noise_rel, size=j_true.size))
    else:
        j_obs = j_true.copy()
    # analytic curvature for the pure-Tafel (irreversible) part
    pA = J_A / j_true
    pB = J_B / j_true
    curv_analytic = (f ** 2) * pA * pB * (alpha_A * n_A - alpha_B * n_B) ** 2
    return {
        "label": "synthetic_ground_truth",
        "scenario": "parallel_two_path",
        "E_V": eta.copy(),
        "j_mA_cm2": j_obs,
        "j_err_mA_cm2": j_sigma if noise_rel > 0.0 else None,
        "eta_V": eta,
        "j_true_mA_cm2": j_true,
        "J_A": J_A,
        "J_B": J_B,
        "meta": {
            "T_K": T_K,
            "R_u": 0.0,
            "j_L": 500.0,
            "assumptions": {"branch": "anodic"},
            "data_type": "synthetic_ground_truth",
            "model": "parallel two paths (cycle rank 2, g=0): 120 mV/dec + 40 mV/dec Tafel branches",
        },
        "truth": {
            "expected": "falsified_ideal",
            "crossover_eta_V": 0.15,
            "analytic_curvature_max_V_inv": float(np.max(curv_analytic)),
            "expected_families": {
                "ideal_unicyclic_plus_first_order_mass_transport": "falsified",
            },
        },
    }


# ---------------------------------------------------------------------------
# Scenario 5: zero-electron chemical step / C1 cone violation
# ---------------------------------------------------------------------------

def zero_electron_chemical_step(
    n_points_per_c: int = 80,
    noise_rel: float = 0.0,
    rng: np.random.Generator | None = None,
    T_K: float = 298.15,
    eta_range: tuple[float, float] = (0.06, 0.16),
    c_values: tuple[float, ...] = (0.5, 0.75, 1.0, 4.0 / 3.0, 2.0),
) -> dict:
    """Blueprint M4 boundary example: m=2, n=(1,0), nu=(0,1), alpha=(0.5,0.5)."""
    f = tafel_f(T_K)
    m, q = 2, 1
    n = np.array([1.0, 0.0])
    alpha = np.array([0.5, 0.5])
    stoich = np.array([[0.0], [1.0]])
    L0 = np.zeros((m, m))
    X, Y = build_terms(m, q, n, alpha, stoich)
    Xf = f * X
    n_tot = float(np.sum(n))
    N = np.sum(stoich, axis=0)
    a = np.concatenate([[n_tot * f], N])
    eta = np.linspace(eta_range[0], eta_range[1], n_points_per_c)
    E_all, j_all, j_err_all, c_all = [], [], [], []
    for c in c_values:
        sigma = math.log(c)
        for e in eta:
            z = np.concatenate([[float(e)], [sigma]])
            out = G_value_grad_hess(z, L0, Xf, Y, a)
            if out is None:
                continue
            G = out[0]
            j_model = math.exp(G)  # mA/cm^2 scale (unit scale)
            E_all.append(float(e))
            j_all.append(j_model)
            c_all.append(float(c))
    E_all = np.array(E_all)
    j_true = np.array(j_all)
    c_arr = np.array(c_all)
    if noise_rel > 0.0:
        if rng is None:
            rng = np.random.default_rng(20261225)
        j_obs = j_true * np.exp(rng.normal(0.0, noise_rel, size=j_true.size))
    else:
        j_obs = j_true.copy()
    j_err = noise_rel * j_true if noise_rel > 0.0 else None
    return {
        "label": "synthetic_ground_truth",
        "scenario": "cone_violation_chemical_step",
        "E_V": E_all,
        "j_mA_cm2": j_obs,
        "j_err_mA_cm2": j_err,
        "c_M": c_arr,
        "j_true_mA_cm2": j_true,
        "meta": {
            "T_K": T_K,
            "R_u": 0.0,
            "j_L": 50.0,
            "stoich_bounds": {"r_min": 0.0, "r_max": 2.0},
            "reference_c_M": 1.0,
            "assumptions": {
                "branch": "anodic",
                "unicyclic": True,
                "all_steps_electrochemical": True,
                "alpha_in_0_1": True,
                "nu_nonnegative": True,
            },
            "data_type": "synthetic_ground_truth",
            "model": "m=2, n=(1,0), nu=(0,1), alpha=(0.5,0.5): zero-electron chemical step; p/alpha outside [0,2]",
        },
        "truth": {
            "expected": "falsified_c1",
            "candidate_family": "unicyclic all-electrochemical cycle with 0 <= r <= 2",
            "true_mechanism_has_zero_electron_step": True,
            "expected_families": {
                "unicyclic_all_electrochemical_with_stoich_bounds": "falsified",
            },
        },
    }


# ---------------------------------------------------------------------------
# Scenario 6: zero-curvature / C1 cone-boundary null model
# ---------------------------------------------------------------------------

def zero_curvature_boundary(
    n_points_per_c: int = 120,
    noise_rel: float = 0.0,
    rng: np.random.Generator | None = None,
    T_K: float = 298.15,
    eta_range: tuple[float, float] = (-0.04, 0.12),
    c_values: tuple[float, ...] = (0.5, 0.75, 1.0, 1.5, 2.0),
) -> dict:
    """Single-step boundary model with exactly zero curvature.

    ``j = c * exp(0.5 * f * (eta - 0.1))`` with ``n = 1``, ``nu = 1``,
    ``alpha = 0.5``: true curvature is identically 0 and the true reaction
    order ``p = 1 = r_max * alpha_app = 2 * 0.5`` lies exactly on the upper
    boundary of the C1 stoichiometric cone.
    """
    f = tafel_f(T_K)
    eta = np.linspace(eta_range[0], eta_range[1], n_points_per_c)
    E_parts, j_parts, c_parts = [], [], []
    for c in c_values:
        j_c = float(c) * np.exp(0.5 * f * (eta - 0.1))
        E_parts.append(eta.copy())
        j_parts.append(j_c)
        c_parts.append(np.full(eta.size, float(c)))
    E_all = np.concatenate(E_parts)
    j_true = np.concatenate(j_parts)
    c_arr = np.concatenate(c_parts)
    if noise_rel > 0.0:
        if rng is None:
            rng = np.random.default_rng(20261226)
        j_obs = j_true * np.exp(rng.normal(0.0, noise_rel, size=j_true.size))
    else:
        j_obs = j_true.copy()
    j_sigma = noise_rel * j_true if noise_rel > 0.0 else None
    return {
        "label": "synthetic_ground_truth",
        "scenario": "zero_curvature_boundary",
        "E_V": E_all,
        "j_mA_cm2": j_obs,
        "j_err_mA_cm2": j_sigma,
        "c_M": c_arr,
        "j_true_mA_cm2": j_true,
        "meta": {
            "T_K": T_K,
            "R_u": 0.0,
            "j_L": 500.0,
            "stoich_bounds": {"steps": [{"n": 1.0, "nu": 1.0, "alpha": 0.5}]},
            "reference_c_M": 1.0,
            "assumptions": {
                "branch": "anodic",
                "unicyclic": True,
                "all_steps_electrochemical": True,
                "alpha_in_0_1": True,
                "nu_nonnegative": True,
            },
            "data_type": "synthetic_ground_truth",
            "model": (
                "single-step boundary model j = c * exp(0.5 f (eta - 0.1)): "
                "zero true curvature, true p = 1 on the C1 cone upper boundary"
            ),
        },
        "truth": {
            "expected": "consistent",
            "true_curvature_V_inv": 0.0,
            "true_order_p": 1.0,
            "r_max_times_alpha_app": 1.0,
            "expected_families": {
                "ideal_unicyclic_plus_first_order_mass_transport": "consistent",
                "frumkin_repulsive_single_cycle": "consistent",
                "unicyclic_all_electrochemical_with_stoich_bounds": "consistent",
            },
        },
    }
