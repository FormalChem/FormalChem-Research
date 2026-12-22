"""Smoothing derivative estimation with bootstrap confidence bounds.

Estimates, from noisy ``(E, j)`` data on a positive anodic branch:

* ``alpha_app(E) = (1/f) d ln j / dE``  (f = F / (R T))
* ``curvature(E) = d alpha_app / dE = (1/f) d^2 ln j / dE^2``

Methods
-------
``local_poly`` (default)
    Local cubic regression (LOESS-style tricube kernel) on ``ln j`` evaluated
    on an interior grid.  The normalised bandwidth is chosen by generalised
    cross-validation (GCV) on the original data and held fixed during
    bootstrap.
``savgol``
    Savitzky-Golay filter (polynomial order 3) on a uniformly resampled
    ``ln j`` grid, with an odd window chosen from the data length.

Uncertainty
-----------
If per-point current error bars ``j_err`` are supplied, a parametric (log-
normal) bootstrap perturbs ``ln j`` with ``N(0, sigma_j / j)``.  Otherwise a
residual bootstrap resamples residuals of the smooth fit.  The random seed is
fixed.  Reported bounds are one-sided 95% bounds (5th and 95th percentiles).

Decision statistic
-----------------
A pointwise 5% quantile taken at the maximum over a dense grid does not control
the family-wise false-positive rate.  We therefore construct a one-sided 95%
simultaneous sup-t lower band (asymptotically calibrated; finite-sample
empirical rates under data-driven bandwidth selection are quantified by
multi-seed Monte Carlo in ``validate.py``): with bootstrap curvature replicates
``curv_b(E)``, pointwise standard error ``sigma(E)`` and the standardised
supremum statistic

    Z^(b) = max_E (curv_b(E) - curv(E)) / (sigma(E) + eps),

the one-sided ``confidence`` critical value ``q`` is the corresponding quantile
of ``Z^(b)`` and the simultaneous lower band is
``curv_low_sim(E) = curv(E) - q * sigma(E)``.  The conservative decision
statistic is ``M_low = max(0, max_E curv_low_sim(E) - curv_atol)`` with a
numerical zero tolerance ``curv_atol = 1e-4`` V^-1 so that spline round-off on
a truly zero-curvature curve cannot trigger a falsification.  ``M_boot_q05`` /
``M_boot_q95`` (percentiles of ``max_E curvature_b(E)``) are reported for
reference only.
"""
from __future__ import annotations

import math
from dataclasses import dataclass

import numpy as np
from scipy.signal import savgol_filter

try:
    from .frumkin_inversion import GAMMA_MIN_SIMPLE  # noqa: F401  (re-export convenience)
except Exception:  # pragma: no cover
    GAMMA_MIN_SIMPLE = 1.0

F_CONST = 96485.33212  # C mol^-1
R_CONST = 8.314462618  # J mol^-1 K^-1
CURV_ATOL = 1e-4  # V^-1 numerical zero tolerance for curvature decisions
_ORDER_ATOL_DEFAULT = 1e-4


def simultaneous_band(point: np.ndarray, boot: np.ndarray | None,
                      confidence: float = 0.95) -> tuple[np.ndarray, np.ndarray, float]:
    """Simultaneous sup-t confidence band from bootstrap replicates.

    Returns ``(lower, upper, q)`` where ``lower = point - q*sigma``,
    ``upper = point + q*sigma`` and ``q`` is the one-sided ``confidence``
    quantile of ``max_E (boot_b(E) - point(E)) / (sigma(E) + eps)``.
    """
    point = np.asarray(point, dtype=float)
    if boot is None or boot.ndim != 2 or boot.shape[1] < 2:
        return point.copy(), point.copy(), 0.0
    sigma = np.std(boot, axis=1, ddof=1)
    sigma = np.where(np.isfinite(sigma), sigma, 0.0)
    denom = sigma + 1e-12
    z = np.max((boot - point[:, None]) / denom[:, None], axis=0)
    q = float(np.percentile(z, 100.0 * confidence))
    if not math.isfinite(q) or q < 0.0:
        q = 0.0
    return point - q * sigma, point + q * sigma, q


def tafel_f(T_K: float) -> float:
    """``f = F / (R T)`` in V^-1."""
    if not (T_K > 0.0):
        raise ValueError("T_K must be positive")
    return F_CONST / (R_CONST * T_K)


@dataclass
class DerivativeEstimate:
    E: np.ndarray
    ln_j_fit: np.ndarray
    alpha_app: np.ndarray
    alpha_lower: np.ndarray
    alpha_upper: np.ndarray
    curvature: np.ndarray
    curvature_lower: np.ndarray
    curvature_upper: np.ndarray
    M_hat: float
    M_low: float
    M_high: float
    M_boot_q05: float
    M_boot_q95: float
    E_at_max: float
    E_at_max_low: float
    bandwidth: float
    method: str
    trim_fraction: float
    sigma_lnj_median: float
    n_boot: int
    seed: int
    f_V_inv: float
    n_points: int
    ln_j_boot: np.ndarray | None = None
    alpha_boot: np.ndarray | None = None
    curv_boot: np.ndarray | None = None
    q_sim: float = 0.0
    M_low_raw: float = 0.0
    curv_atol: float = CURV_ATOL

    def to_dict(self) -> dict:
        return {
            "E_V": self.E.tolist(),
            "ln_j_fit": self.ln_j_fit.tolist(),
            "alpha_app": self.alpha_app.tolist(),
            "alpha_app_lower": self.alpha_lower.tolist(),
            "alpha_app_upper": self.alpha_upper.tolist(),
            "curvature_V_inv": self.curvature.tolist(),
            "curvature_lower_V_inv": self.curvature_lower.tolist(),
            "curvature_upper_V_inv": self.curvature_upper.tolist(),
            "M_hat_V_inv": self.M_hat,
            "M_low_V_inv": self.M_low,
            "M_high_V_inv": self.M_high,
            "M_boot_q05_V_inv": self.M_boot_q05,
            "M_boot_q95_V_inv": self.M_boot_q95,
            "E_at_max_V": self.E_at_max,
            "E_at_max_low_V": self.E_at_max_low,
            "bandwidth_normalized": self.bandwidth,
            "method": self.method,
            "trim_fraction": self.trim_fraction,
            "sigma_lnj_median": self.sigma_lnj_median,
            "n_boot": self.n_boot,
            "seed": self.seed,
            "f_V_inv": self.f_V_inv,
            "n_points": self.n_points,
        }


def _tricube(u: np.ndarray) -> np.ndarray:
    a = np.abs(u)
    w = np.zeros_like(a)
    mask = a < 1.0
    w[mask] = (1.0 - a[mask] ** 3) ** 3
    return w


def _local_poly_solve(t: np.ndarray, tg: np.ndarray, y: np.ndarray, h: float,
                      degree: int = 3) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Batched local polynomial regression at centres ``tg``.

    Returns coefficients array (len(tg), degree+1) in the scaled coordinate
    ``u = (t - tg)/h``.  Supports y of shape (n,) or (n, B) (multiple RHS).
    """
    n = t.size
    ng = tg.size
    u = (t[None, :] - tg[:, None]) / h  # (ng, n)
    w = _tricube(u)
    # design matrix powers
    powers = [u ** d for d in range(degree + 1)]  # each (ng, n)
    # AtWA[a, b] = sum_i w_i u_i^(a+b)
    AtWA = np.empty((ng, degree + 1, degree + 1))
    for a in range(degree + 1):
        for b in range(a, degree + 1):
            val = np.sum(w * powers[a] * powers[b], axis=1)
            AtWA[:, a, b] = val
            AtWA[:, b, a] = val
    # tiny ridge for numerical stability where a kernel has too few points
    ridge = 1e-12 * np.maximum(1.0, np.abs(np.diagonal(AtWA, axis1=1, axis2=2).max(axis=1)))
    for a in range(degree + 1):
        AtWA[:, a, a] += ridge
    if y.ndim == 1:
        rhs = np.empty((ng, degree + 1))
        for a in range(degree + 1):
            rhs[:, a] = np.sum(w * powers[a] * y[None, :], axis=1)
        try:
            coef = np.linalg.solve(AtWA, rhs[:, :, None])[:, :, 0]
        except np.linalg.LinAlgError as exc:  # pragma: no cover - defensive
            raise ValueError("local polynomial normal equations are singular; increase bandwidth") from exc
    else:
        # y shape (n, B) -> rhs (ng, degree+1, B)
        rhs = np.empty((ng, degree + 1, y.shape[1]))
        for a in range(degree + 1):
            rhs[:, a, :] = np.einsum("gn,gnb->gb", w * powers[a], y[None, :, :])
        try:
            coef = np.linalg.solve(AtWA, rhs)
        except np.linalg.LinAlgError as exc:  # pragma: no cover - defensive
            raise ValueError("local polynomial normal equations are singular; increase bandwidth") from exc
    return coef, w, AtWA


def _gcv_select_bandwidth(t: np.ndarray, y: np.ndarray, sigma: np.ndarray | None) -> float:
    """Select normalised bandwidth by GCV on a candidate grid."""
    n = t.size
    candidates = np.array([0.05, 0.07, 0.09, 0.12, 0.16, 0.20, 0.25, 0.31, 0.38, 0.46, 0.55])
    # ensure the kernel contains enough points at the data centres
    min_eff = min(12.0, max(6.0, 0.05 * n))
    best_h = 0.25
    best_score = math.inf
    degree = 3
    for h in candidates:
        u = (t[None, :] - t[:, None]) / h  # (n, n)
        w = _tricube(u)
        eff = np.sum(w, axis=1)
        if np.median(eff) < min_eff:
            continue
        powers = [u ** d for d in range(degree + 1)]
        AtWA = np.empty((n, degree + 1, degree + 1))
        for a in range(degree + 1):
            for b in range(a, degree + 1):
                val = np.sum(w * powers[a] * powers[b], axis=1)
                AtWA[:, a, b] = val
                AtWA[:, b, a] = val
        ridge = 1e-12 * np.maximum(1.0, np.abs(np.diagonal(AtWA, axis1=1, axis2=2).max(axis=1)))
        for a in range(degree + 1):
            AtWA[:, a, a] += ridge
        rhs = np.empty((n, degree + 1))
        for a in range(degree + 1):
            rhs[:, a] = np.sum(w * powers[a] * y[None, :], axis=1)
        coef = np.linalg.solve(AtWA, rhs[:, :, None])[:, :, 0]
        yhat = coef[:, 0]
        # leverage at centre: w_ii * [(AtWA)^{-1}]_{00}
        inv00 = np.linalg.inv(AtWA)[:, 0, 0]
        lev = w[np.arange(n), np.arange(n)] * inv00
        resid = y - yhat
        if sigma is not None:
            # weighted GCV with known relative variance
            var = np.maximum(sigma ** 2, 1e-24)
            # normalised residuals by sigma; effective dof approx sum(lev)
            score = np.mean((resid ** 2) / var) / max(1e-6, (1.0 - np.mean(lev)) ** 2)
        else:
            score = np.mean(resid ** 2) / max(1e-6, (1.0 - np.mean(lev)) ** 2)
        if np.isfinite(score) and score < best_score:
            best_score = score
            best_h = float(h)
    return best_h


def _select_bandwidth_mse(t: np.ndarray, y: np.ndarray, sigma: np.ndarray,
                          span: float, f: float) -> float:
    """Bandwidth for second-derivative estimation by bias^2 + variance MSE.

    GCV on the function fit can pick very small bandwidths on noisy sparse data
    and inflate curvature noise.  Here we evaluate, on a candidate grid, the
    exact local-cubic variance of ``d alpha_app/dE`` against the leading
    smoothing bias estimated from a quartic pilot ``y''''``.  A GCV fallback is
    used for very small samples.
    """
    n = t.size
    if n < 20:
        return _gcv_select_bandwidth(t, y, sigma)
    candidates = np.array([0.05, 0.07, 0.09, 0.12, 0.16, 0.20, 0.25,
                           0.31, 0.38, 0.46, 0.55, 0.65])
    tg = np.linspace(0.1, 0.9, 60)
    hp = min(0.55, max(0.35, 20.0 / n))
    try:
        coef4, _, _ = _local_poly_solve(t, tg, y, hp, degree=4)
        y4 = coef4[:, 4] * 24.0 / (hp ** 4)
    except Exception:
        return _gcv_select_bandwidth(t, y, sigma)
    if not np.all(np.isfinite(y4)):
        return _gcv_select_bandwidth(t, y, sigma)
    sigma2 = np.maximum(np.asarray(sigma, dtype=float) ** 2, 1e-24)
    best_h: float | None = None
    best_mse = math.inf
    for h in candidates:
        u = (t[None, :] - tg[:, None]) / float(h)
        w = _tricube(u)
        if np.any(np.sum(w > 0.0, axis=1) < 8):
            continue
        p0 = np.ones_like(u)
        P = np.stack([p0, u, u ** 2, u ** 3], axis=0)  # (4, ng, n)
        M = np.einsum("gn,agn,bgn->gab", w, P, P)
        ridge = 1e-12 * np.maximum(1.0, np.abs(np.diagonal(M, axis1=1, axis2=2).max(axis=1)))
        idx = np.arange(4)
        M[:, idx, idx] += ridge[:, None]
        e2 = np.zeros((tg.size, 4))
        e2[:, 2] = 1.0
        try:
            V = np.linalg.solve(M, e2[:, :, None])[:, :, 0]
        except np.linalg.LinAlgError:
            continue
        VP = np.einsum("ga,agn->gn", V, P)
        var_c2 = np.einsum("n,gn->g", sigma2, (w * VP) ** 2)
        var_alpha = 4.0 * var_c2 / (f ** 2 * span ** 4 * float(h) ** 4)
        u4 = u ** 4
        b4 = np.einsum("gn,agn->ga", w * u4, P)
        c2proj = np.einsum("ga,ga->g", V, b4)
        bias = c2proj * (float(h) ** 4) * y4 / 24.0 * 2.0 / (f * span ** 2 * float(h) ** 2)
        mse = float(np.mean(var_alpha + bias ** 2))
        if np.isfinite(mse) and mse < best_mse:
            best_mse = mse
            best_h = float(h)
    if best_h is None:
        return _gcv_select_bandwidth(t, y, sigma)
    return best_h


def smooth_ln_j_at_data(
    E: np.ndarray,
    j: np.ndarray,
    j_err: np.ndarray | None = None,
    T_K: float = 298.15,
    method: str = "local_poly",
) -> np.ndarray:
    """Return smoothed ``ln j`` at the original data potentials (same order)."""
    E = np.asarray(E, dtype=float)
    j = np.asarray(j, dtype=float)
    if E.size < 4 or not np.all(j > 0.0):
        return np.log(np.maximum(j, 1e-300))
    order = np.argsort(E, kind="mergesort")
    Es = E[order]
    js = j[order]
    jes = None if j_err is None else np.asarray(j_err, dtype=float)[order]
    ln_j = np.log(js)
    # collapse duplicate potentials
    unique_E, inv = np.unique(Es, return_inverse=True)
    if unique_E.size != Es.size:
        counts = np.bincount(inv)
        ln_u = np.bincount(inv, weights=ln_j) / counts
        if jes is not None and np.all(np.isfinite(jes)):
            sig_u = np.sqrt(np.bincount(inv, weights=(jes / js) ** 2)) / counts
        else:
            sig_u = _estimate_sigma_lnj(ln_u, None, np.exp(ln_u))
        map_back = inv
    else:
        ln_u = ln_j
        sig_u = _estimate_sigma_lnj(ln_u, jes, js)
        map_back = None
    span = float(unique_E[-1] - unique_E[0])
    if span <= 0.0 or unique_E.size < 4:
        yhat = ln_u
    else:
        t = (unique_E - unique_E[0]) / span
        f = tafel_f(T_K)
        if method == "savgol":
            n_u = max(8, min(200, unique_E.size))
            E_un = np.linspace(unique_E[0], unique_E[-1], n_u)
            y_un = np.interp(E_un, unique_E, ln_u)
            win = max(5, min(n_u if n_u % 2 == 1 else n_u - 1,
                             int(round(0.25 * n_u)) | 1))
            if win % 2 == 0:
                win -= 1
            poly = min(3, win - 1)
            smooth_un = savgol_filter(y_un, win, poly, deriv=0)
            yhat = np.interp(unique_E, E_un, smooth_un)
        else:
            h = _select_bandwidth_mse(t, ln_u, sig_u, span, f)
            coef, _, _ = _local_poly_solve(t, t, ln_u, h, degree=3)
            yhat = coef[:, 0]
    if map_back is not None:
        yhat_sorted = yhat[map_back]
    else:
        yhat_sorted = yhat
    out = np.empty_like(yhat_sorted)
    out[order] = yhat_sorted
    return out


def _estimate_sigma_lnj(ln_j: np.ndarray, j_err: np.ndarray | None, j: np.ndarray) -> np.ndarray:
    if j_err is not None:
        return np.maximum(j_err / np.maximum(j, 1e-300), 1e-12)
    n = ln_j.size
    if n >= 10:
        d4 = np.diff(ln_j, 4)
        mad = np.median(np.abs(d4 - np.median(d4)))
        sigma = 1.4826 * mad / math.sqrt(70.0)
    elif n >= 5:
        d2 = np.diff(ln_j, 2)
        mad = np.median(np.abs(d2 - np.median(d2)))
        sigma = 1.4826 * mad / math.sqrt(6.0)
    else:
        sigma = 0.0
    if not np.isfinite(sigma) or sigma <= 0.0:
        sigma = 1e-4 * max(1.0, float(np.ptp(ln_j)))
    return np.full(n, max(sigma, 1e-9))


def estimate_derivatives(
    E: np.ndarray,
    j: np.ndarray,
    j_err: np.ndarray | None = None,
    T_K: float = 298.15,
    method: str = "local_poly",
    n_boot: int = 500,
    seed: int = 20261222,
    trim_fraction: float = 0.1,
    n_grid: int = 120,
    confidence: float = 0.95,
    savgol_window_fraction: float = 0.25,
) -> DerivativeEstimate:
    """Estimate alpha_app(E), its derivative and conservative confidence bounds."""
    E = np.asarray(E, dtype=float)
    j = np.asarray(j, dtype=float)
    if E.ndim != 1 or j.ndim != 1 or E.size != j.size:
        raise ValueError("E and j must be 1-D arrays of equal length")
    if E.size < 8:
        raise ValueError("at least 8 points are required for curvature estimation")
    if not np.all(np.isfinite(E)) or not np.all(np.isfinite(j)):
        raise ValueError("E and j must be finite")
    if not np.all(j > 0.0):
        raise ValueError("currents must be strictly positive (positive anodic branch)")
    if not (0.0 <= trim_fraction < 0.45):
        raise ValueError("trim_fraction must be in [0, 0.45)")
    if method not in {"local_poly", "savgol"}:
        raise ValueError("method must be 'local_poly' or 'savgol'")

    j_err_arr = None
    if j_err is not None:
        j_err_arr = np.asarray(j_err, dtype=float)
        if j_err_arr.shape != j.shape:
            raise ValueError("j_err must have the same length as j")
        if np.any(~np.isfinite(j_err_arr)) or np.any(j_err_arr < 0):
            raise ValueError("j_err must be finite and non-negative")
    if not (0.0 < confidence < 1.0):
        raise ValueError("confidence must be in (0, 1)")

    f = tafel_f(T_K)
    order = np.argsort(E, kind="mergesort")
    E = E[order]
    j = j[order]
    if j_err_arr is not None:
        j_err_arr = j_err_arr[order]
    # collapse exact duplicate potentials by averaging ln j
    unique_E, inv = np.unique(E, return_inverse=True)
    if unique_E.size != E.size:
        ln_j0 = np.log(j)
        sums = np.bincount(inv, weights=ln_j0)
        counts = np.bincount(inv)
        ln_j = sums / counts
        if j_err_arr is not None:
            var = np.bincount(inv, weights=(j_err_arr / j) ** 2)
            sigma_lnj = np.sqrt(var) / counts
            sigma_lnj = np.maximum(sigma_lnj, 1e-12)
        else:
            sigma_lnj = None
        E = unique_E
        j = np.exp(ln_j)
    else:
        ln_j = np.log(j)
        sigma_lnj = None
    if sigma_lnj is None:
        sigma_lnj = _estimate_sigma_lnj(ln_j, j_err_arr, j)
    n = E.size

    Emin, Emax = float(E[0]), float(E[-1])
    span = Emax - Emin
    if span <= 0.0:
        raise ValueError("potential range must be non-zero")
    t = (E - Emin) / span
    t_lo = trim_fraction
    t_hi = 1.0 - trim_fraction
    if t_hi <= t_lo:
        raise ValueError("trim_fraction leaves no interior evaluation grid")
    tg = np.linspace(t_lo, t_hi, n_grid)
    Eg = Emin + tg * span

    rng = np.random.default_rng(seed)
    # one-sided bounds at 95%: lower = (1-confidence)*100 = 5th percentile
    lower_q = 100.0 * (1.0 - confidence)
    upper_q = 100.0 * confidence

    if method == "local_poly":
        h = _select_bandwidth_mse(t, ln_j, sigma_lnj, span, f)
        # point estimate
        coef, _, _ = _local_poly_solve(t, tg, ln_j, h, degree=3)
        ln_j_fit = coef[:, 0]
        # local expansion u = (t - tg)/h -> d/dt = (1/h) d/du
        alpha = (coef[:, 1] / (h * span)) / f
        curvature = (2.0 * coef[:, 2] / (h * span) ** 2) / f

        # bootstrap replicates on the same grid (fixed bandwidth)
        n_boot = max(0, int(n_boot))
        if n_boot > 0:
            if j_err_arr is not None:
                eps = rng.normal(0.0, 1.0, size=(n, n_boot)) * sigma_lnj[:, None]
                Yb = ln_j[:, None] + eps
            else:
                # residual bootstrap around the smooth fit at the data points
                coef_data, _, _ = _local_poly_solve(t, t, ln_j, h, degree=3)
                smooth_data = coef_data[:, 0]
                resid = ln_j - smooth_data
                resid = resid - np.mean(resid)
                idx = rng.integers(0, n, size=(n, n_boot))
                Yb = smooth_data[:, None] + resid[idx]
            coef_b, _, _ = _local_poly_solve(t, tg, Yb, h, degree=3)  # (ng, 4, B)
            alpha_b = (coef_b[:, 1, :] / (h * span)) / f
            curv_b = (2.0 * coef_b[:, 2, :] / (h * span) ** 2) / f
            alpha_lower = np.percentile(alpha_b, lower_q, axis=1)
            alpha_upper = np.percentile(alpha_b, upper_q, axis=1)
            curv_lower, curv_upper, q_sim = simultaneous_band(
                curvature, curv_b, confidence)
            max_b = np.max(curv_b, axis=0)
            M_boot_q05 = float(np.percentile(max_b, lower_q))
            M_boot_q95 = float(np.percentile(max_b, upper_q))
            ln_j_boot = coef_b[:, 0, :]
            alpha_boot = alpha_b
            curv_boot = curv_b
        else:
            alpha_lower = alpha_upper = alpha
            curv_lower = curv_upper = curvature
            M_boot_q05 = M_boot_q95 = float(np.max(curvature))
            ln_j_boot = None
            alpha_boot = None
            curv_boot = None
            q_sim = 0.0
    else:
        # Savitzky-Golay on a uniform resampling of ln j
        n_uniform = max(20, min(400, 2 * n))
        E_u = np.linspace(Emin, Emax, n_uniform)
        y_u = np.interp(E_u, E, ln_j)
        # interpolate sigma as well (for bootstrap noise)
        sig_u = np.interp(E_u, E, sigma_lnj)
        delta = E_u[1] - E_u[0]
        win = int(round(savgol_window_fraction * n_uniform))
        if win % 2 == 0:
            win += 1
        win = max(7, min(win, n_uniform if n_uniform % 2 == 1 else n_uniform - 1))
        if win % 2 == 0:
            win -= 1
        poly_order = min(3, win - 1)
        h = savgol_window_fraction
        d1_u = savgol_filter(y_u, win, poly_order, deriv=1, delta=delta)
        d2_u = savgol_filter(y_u, win, poly_order, deriv=2, delta=delta)
        # evaluate on interior grid by interpolation
        al_u = d1_u / f
        cu_u = d2_u / f
        alpha = np.interp(Eg, E_u, al_u)
        curvature = np.interp(Eg, E_u, cu_u)
        # trim edge regions of the uniform grid as well (already trimmed by Eg)
        ln_j_fit = np.interp(Eg, E_u, y_u)
        n_boot = max(0, int(n_boot))
        if n_boot > 0:
            if j_err_arr is not None:
                eps = rng.normal(0.0, 1.0, size=(n_uniform, n_boot)) * sig_u[:, None]
                Yb = y_u[:, None] + eps
            else:
                # residuals against savgol fit on the uniform grid
                smooth_u = savgol_filter(y_u, win, poly_order, deriv=0)
                resid = y_u - smooth_u
                resid = resid - np.mean(resid)
                idx = rng.integers(0, n_uniform, size=(n_uniform, n_boot))
                Yb = smooth_u[:, None] + resid[idx]
            d1_b = savgol_filter(Yb, win, poly_order, deriv=1, delta=delta, axis=0)
            d2_b = savgol_filter(Yb, win, poly_order, deriv=2, delta=delta, axis=0)
            alpha_b = np.empty((n_grid, n_boot))
            curv_b = np.empty((n_grid, n_boot))
            for b in range(n_boot):
                alpha_b[:, b] = np.interp(Eg, E_u, d1_b[:, b] / f)
                curv_b[:, b] = np.interp(Eg, E_u, d2_b[:, b] / f)
            alpha_lower = np.percentile(alpha_b, lower_q, axis=1)
            alpha_upper = np.percentile(alpha_b, upper_q, axis=1)
            curv_lower, curv_upper, q_sim = simultaneous_band(
                curvature, curv_b, confidence)
            max_b = np.max(curv_b, axis=0)
            M_boot_q05 = float(np.percentile(max_b, lower_q))
            M_boot_q95 = float(np.percentile(max_b, upper_q))
            ln_j_boot = np.empty((n_grid, n_boot))
            for b in range(n_boot):
                ln_j_boot[:, b] = np.interp(Eg, E_u, Yb[:, b])
            alpha_boot = alpha_b
            curv_boot = curv_b
        else:
            alpha_lower = alpha_upper = alpha
            curv_lower = curv_upper = curvature
            M_boot_q05 = M_boot_q95 = float(np.max(curvature))
            ln_j_boot = None
            alpha_boot = None
            curv_boot = None
            q_sim = 0.0

    idx_max = int(np.argmax(curvature))
    idx_max_low = int(np.argmax(curv_lower))
    M_hat = float(curvature[idx_max])
    M_low_raw = float(np.max(curv_lower))
    M_low = max(0.0, M_low_raw - CURV_ATOL)
    M_high = float(np.max(curv_upper))

    return DerivativeEstimate(
        E=Eg,
        ln_j_fit=ln_j_fit,
        alpha_app=alpha,
        alpha_lower=alpha_lower,
        alpha_upper=alpha_upper,
        curvature=curvature,
        curvature_lower=curv_lower,
        curvature_upper=curv_upper,
        M_hat=M_hat,
        M_low=M_low,
        M_high=M_high,
        M_boot_q05=M_boot_q05,
        M_boot_q95=M_boot_q95,
        E_at_max=float(Eg[idx_max]),
        E_at_max_low=float(Eg[idx_max_low]),
        bandwidth=float(h),
        method=method,
        trim_fraction=trim_fraction,
        sigma_lnj_median=float(np.median(sigma_lnj)),
        n_boot=n_boot,
        seed=int(seed),
        f_V_inv=f,
        n_points=int(n),
        ln_j_boot=ln_j_boot,
        alpha_boot=alpha_boot,
        curv_boot=curv_boot,
        q_sim=float(q_sim),
        M_low_raw=M_low_raw,
        curv_atol=CURV_ATOL,
    )
