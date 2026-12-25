"""Periodic shooting solver for the 5-species CO2RR/HER network.

The model mirrors ``Conjectures/ElectrocatalysisGlobalLimits/NonlinearCO2RR.lean``:

Species ``(s, h, c, y, z)`` = (vacancy, *H, *CO, *CHO, *OCCOH) and the
explicitly frozen 5-dimensional mass-action vector field

    F_s = -(kVp + kHm + kAp) s + (kVm + kHp) h + kAm c + k1d y + k2 c^2 + k2d z
    F_h =  (kVp + kHm) s - (kVm + kHp) h
    F_c =  kAp s - (kAm + k1) c - 2 k2 c^2
    F_y =  k1 c - k1d y
    F_z =  k2 c^2 - k2d z

with Butler-Volmer rate constants ``CO2RRBVParams`` (the two-electron CO2
activation step uses ``alpha_A/2`` with total charge ``2f``, i.e.
``kAp = kA0p exp(alpha_A f eta)`` and ``kAm = kA0m exp(-(2-alpha_A) f eta)``).

The two-level square wave applies ``eta1`` for duration ``delta * T`` and
``eta2`` for ``(1 - delta) * T`` (frequency ``f_sw = 1/T``).

The periodic orbit is found by Newton shooting on the monodromy flow map,
restricted to the 4 free simplex coordinates.  Integrals of the C1, C2 and
HER fluxes are carried as augmented ODE states, so time-averaged Faradaic
efficiencies are computed to ODE tolerance (Radau, rtol=1e-11, atol=1e-14).
The bulk scan uses LSODA (stiff Adams/BDF switching); independent BDF and
Radau integrations from converged initial conditions cross-check the periodic
residual and Faradaic efficiency.
"""

from __future__ import annotations

import argparse
import csv
import json
import math
import os
import sys
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp

# ---------------------------------------------------------------------------
# Default high-absolute-FE witness (full CO2RRBVParams from pract1_runs C2)
# ---------------------------------------------------------------------------

DEFAULT_CO2RR_PARAMS = dict(
    f=38.9217,
    aV=0.487014, aH=0.337958, aA=0.795068,
    a1=0.648692, a1d=0.335047, a2=0.157192, a2d=0.225876,
    kV0p=2.945339, kV0m=3.007403,
    kH0p=0.000207, kH0m=0.000212,
    kA0p=0.003691, kA0m=7.930723,
    k10=0.000114, k1d0=0.003093,
    k20=0.003178, k2d0=0.252083,
)
DEFAULT_ETA1 = 0.1225
DEFAULT_ETA2 = 0.2708
DEFAULT_DELTA = 0.5822


# ---------------------------------------------------------------------------
# Rate constants and closed-form steady state (NonlinearCO2RR.lean mirror)
# ---------------------------------------------------------------------------

def co2rr_rates_at(p: dict, eta: float) -> dict:
    """Butler-Volmer rate constants of ``CO2RRBVParams`` at overpotential ``eta``."""
    f = float(p["f"])

    def bvf(k0, a, fe):
        return k0 * math.exp(a * fe * eta)

    def bvr(k0, a, fe):
        return k0 * math.exp(-(1.0 - a) * fe * eta)

    return dict(
        kVp=bvf(p["kV0p"], p["aV"], f),
        kVm=bvr(p["kV0m"], p["aV"], f),
        kHp=bvf(p["kH0p"], p["aH"], f),
        kHm=bvr(p["kH0m"], p["aH"], f),
        kAp=bvf(p["kA0p"], p["aA"] / 2.0, 2.0 * f),
        kAm=bvr(p["kA0m"], p["aA"] / 2.0, 2.0 * f),
        k1=bvf(p["k10"], p["a1"], f),
        k1d=bvf(p["k1d0"], p["a1d"], f),
        k2=bvf(p["k20"], p["a2"], f),
        k2d=bvf(p["k2d0"], p["a2d"], f),
    )


def co2rr_observables(r: dict) -> dict:
    """Closed-form unique positive steady state and fluxes (Lean Q1/Q2/steadyCO)."""
    rH = (r["kVp"] + r["kHm"]) / (r["kVm"] + r["kHp"])
    Q1 = (1.0 + rH) * ((r["kAm"] + r["k1"]) / r["kAp"]) + 1.0 + r["k1"] / r["k1d"]
    Q2 = (1.0 + rH) * (2.0 * r["k2"] / r["kAp"]) + r["k2"] / r["k2d"]
    c = 2.0 / (Q1 + math.sqrt(Q1 * Q1 + 4.0 * Q2))
    s = ((r["kAm"] + r["k1"]) * c + 2.0 * r["k2"] * c * c) / r["kAp"]
    h = rH * s
    y = (r["k1"] / r["k1d"]) * c
    z = (r["k2"] / r["k2d"]) * c * c
    Jc1 = r["k1"] * c
    Jc2 = r["k2"] * c * c
    Jher = r["kHp"] * h - r["kHm"] * s
    D = 8.0 * Jc1 + 12.0 * Jc2 + 2.0 * Jher
    FE = (8.0 * Jc1 + 12.0 * Jc2) / D if D != 0 else float("nan")
    chi = (r["k2"] / (r["k1"] ** 2)) * (r["kAp"] / (1.0 + rH))
    return dict(
        rH=rH, Q1=Q1, Q2=Q2, c=c, s=s, h=h, y=y, z=z,
        Jc1=Jc1, Jc2=Jc2, Jher=Jher, D=D,
        FE_CO2RR=FE, chi=chi, branchRatio=Jc2 / Jc1,
        steady_state=np.array([s, h, c, y, z], dtype=float),
    )


def co2rr_avg_rates(p: dict, eta1: float, eta2: float, delta: float) -> dict:
    r1 = co2rr_rates_at(p, eta1)
    r2 = co2rr_rates_at(p, eta2)
    return {k: delta * r1[k] + (1.0 - delta) * r2[k] for k in r1}


def fast_limit_fe(p: dict, eta1: float, eta2: float, delta: float) -> dict:
    """Fast-pulse limit: static network at averaged rates (C2 fast limit)."""
    return co2rr_observables(co2rr_avg_rates(p, eta1, eta2, delta))


def slow_limit_fe(p: dict, eta1: float, eta2: float, delta: float) -> float:
    """Slow-pulse limit: flux-weighted average of static FEs (C1)."""
    o1 = co2rr_observables(co2rr_rates_at(p, eta1))
    o2 = co2rr_observables(co2rr_rates_at(p, eta2))
    num = delta * (8.0 * o1["Jc1"] + 12.0 * o1["Jc2"]) + \
        (1.0 - delta) * (8.0 * o2["Jc1"] + 12.0 * o2["Jc2"])
    den = delta * o1["D"] + (1.0 - delta) * o2["D"]
    return float(num / den)


def static_fe_window_max(p: dict, eta1: float, eta2: float, n: int = 401) -> dict:
    """Maximum static FE on the potential window [eta1, eta2]."""
    lo, hi = (eta1, eta2) if eta1 <= eta2 else (eta2, eta1)
    etas = np.linspace(lo, hi, n)
    fes = np.array([co2rr_observables(co2rr_rates_at(p, float(e)))["FE_CO2RR"]
                    for e in etas])
    idx = int(np.argmax(fes))
    return {
        "FE_static_max": float(fes[idx]),
        "eta_static_max": float(etas[idx]),
        "grid": etas.tolist(),
        "FE_grid": fes.tolist(),
    }


# ---------------------------------------------------------------------------
# Vector field, Jacobian and augmented integrals
# ---------------------------------------------------------------------------

def co2rr_rhs(y, r: dict) -> np.ndarray:
    """The frozen 5-dimensional vector field ``co2rrVF``."""
    s, h, c, yc, z = y
    kVp, kVm, kHp, kHm = r["kVp"], r["kVm"], r["kHp"], r["kHm"]
    kAp, kAm, k1, k1d, k2, k2d = r["kAp"], r["kAm"], r["k1"], r["k1d"], r["k2"], r["k2d"]
    return np.array([
        -(kVp + kHm + kAp) * s + (kVm + kHp) * h + kAm * c + k1d * yc +
        k2 * c * c + k2d * z,
        (kVp + kHm) * s - (kVm + kHp) * h,
        kAp * s - (kAm + k1) * c - 2.0 * k2 * c * c,
        k1 * c - k1d * yc,
        k2 * c * c - k2d * z,
    ])


def co2rr_jac(y, r: dict) -> np.ndarray:
    """Analytic 5x5 Jacobian of ``co2rrVF``."""
    s, h, c, yc, z = y
    kVp, kVm, kHp, kHm = r["kVp"], r["kVm"], r["kHp"], r["kHm"]
    kAp, kAm, k1, k1d, k2, k2d = r["kAp"], r["kAm"], r["k1"], r["k1d"], r["k2"], r["k2d"]
    J = np.zeros((5, 5))
    J[0, 0] = -(kVp + kHm + kAp)
    J[0, 1] = kVm + kHp
    J[0, 2] = kAm + 2.0 * k2 * c
    J[0, 3] = k1d
    J[0, 4] = k2d
    J[1, 0] = kVp + kHm
    J[1, 1] = -(kVm + kHp)
    J[2, 0] = kAp
    J[2, 2] = -(kAm + k1) - 4.0 * k2 * c
    J[3, 2] = k1
    J[3, 3] = -k1d
    J[4, 2] = 2.0 * k2 * c
    J[4, 4] = -k2d
    return J


# Accumulator order: [I_num, I_den, I_c1, I_c2, I_her]
def _aug_rhs(t, y, r: dict) -> np.ndarray:
    state = y[:5]
    s, h, c, yc, z = state
    kHp, kHm = r["kHp"], r["kHm"]
    k1, k2 = r["k1"], r["k2"]
    Jc1 = k1 * c
    Jc2 = k2 * c * c
    Jher = kHp * h - kHm * s
    num = 8.0 * Jc1 + 12.0 * Jc2
    den = num + 2.0 * Jher
    out = np.empty(10)
    out[:5] = co2rr_rhs(state, r)
    out[5] = num
    out[6] = den
    out[7] = Jc1
    out[8] = Jc2
    out[9] = Jher
    return out


def _aug_jac(t, y, r: dict) -> np.ndarray:
    state = y[:5]
    s, h, c, yc, z = state
    kHp, kHm = r["kHp"], r["kHm"]
    k1, k2 = r["k1"], r["k2"]
    J = np.zeros((10, 10))
    J[:5, :5] = co2rr_jac(state, r)
    # d(I_num)/dstate = d(8 k1 c + 12 k2 c^2)/dstate
    J[5, 2] = 8.0 * k1 + 24.0 * k2 * c
    # d(I_den)/dstate = d(num + 2(kHp h - kHm s))/dstate
    J[6, 0] = -2.0 * kHm
    J[6, 1] = 2.0 * kHp
    J[6, 2] = 8.0 * k1 + 24.0 * k2 * c
    J[7, 2] = k1
    J[8, 2] = 2.0 * k2 * c
    J[9, 0] = -kHm
    J[9, 1] = kHp
    return J


def integrate_segment(theta0, r: dict, duration: float, method: str = "LSODA",
                      rtol: float = 1e-11, atol: float = 1e-14):
    """Integrate state + flux accumulators over one constant-rate segment."""
    if duration <= 0:
        raise ValueError("duration must be positive")
    y0 = np.zeros(10)
    y0[:5] = theta0
    sol = solve_ivp(
        lambda t, y: _aug_rhs(t, y, r),
        (0.0, duration), y0,
        method=method, jac=lambda t, y: _aug_jac(t, y, r),
        rtol=rtol, atol=atol,
    )
    if not sol.success:
        raise RuntimeError(f"ODE integration failed: {sol.message}")
    yf = sol.y[:, -1]
    return yf[:5], yf[5:]


def _flow_map(theta0, r1: dict, r2: dict, t1: float, t2: float,
              method: str = "LSODA", rtol: float = 1e-11, atol: float = 1e-14):
    y1, I1 = integrate_segment(theta0, r1, t1, method=method, rtol=rtol, atol=atol)
    y2, I2 = integrate_segment(y1, r2, t2, method=method, rtol=rtol, atol=atol)
    return y2, I1 + I2


def _theta_from_x(x: np.ndarray) -> np.ndarray:
    return np.array([x[0], x[1], x[2], x[3], 1.0 - np.sum(x)], dtype=float)


def periodic_orbit_square(p: dict, eta1: float, eta2: float, delta: float, T: float,
                          theta_guess=None, method: str = "LSODA",
                          rtol: float = 1e-11, atol: float = 1e-14,
                          tol: float = 1e-11, max_iter: int = 40,
                          verbose: bool = False) -> dict:
    """Find the T-periodic orbit of a two-level square wave by Newton shooting.

    Returns a dictionary containing the converged initial/final occupancies,
    the full 5-component periodic residual, the time-averaged C1/C2/HER
    fluxes and the time-averaged Faradaic efficiency ``FE_CO2RR``.
    """
    if not (0.0 < delta < 1.0):
        raise ValueError("delta must lie strictly between 0 and 1")
    if T <= 0:
        raise ValueError("T must be positive")
    r1 = co2rr_rates_at(p, eta1)
    r2 = co2rr_rates_at(p, eta2)
    t1 = delta * T
    t2 = (1.0 - delta) * T

    if theta_guess is None:
        theta0 = co2rr_observables(co2rr_avg_rates(p, eta1, eta2, delta))["steady_state"]
    else:
        theta0 = np.asarray(theta_guess, dtype=float).copy()
        theta0 = np.maximum(theta0, 0.0)
        theta0 = theta0 / np.sum(theta0)
    x = theta0[:4].copy()

    converged = False
    iterations = 0
    y_end = None
    integrals = None
    residual_norm = float("inf")

    for it in range(max_iter):
        iterations = it + 1
        theta = _theta_from_x(x)
        y_end, integrals = _flow_map(theta, r1, r2, t1, t2, method=method,
                                     rtol=rtol, atol=atol)
        res = y_end[:4] - x
        residual_norm = float(np.max(np.abs(res)))
        if verbose:
            print(f"  iter {it}: residual={residual_norm:.3e} theta={theta}")
        if residual_norm < tol:
            converged = True
            break

        # Forward-difference 4x4 Jacobian of the shooting residual.
        J = np.empty((4, 4))
        h = 1e-6
        for j in range(4):
            xp = x.copy()
            xp[j] += h
            yp, _ = _flow_map(_theta_from_x(xp), r1, r2, t1, t2, method=method,
                              rtol=rtol, atol=atol)
            J[:, j] = ((yp[:4] - xp) - res) / h
        try:
            dx = np.linalg.solve(J, -res)
        except np.linalg.LinAlgError:
            dx = np.linalg.lstsq(J, -res, rcond=None)[0]
        if not np.all(np.isfinite(dx)):
            dx = np.zeros(4)

        # Damped Newton with residual-norm line search.
        step = 1.0
        accepted = False
        for _ in range(12):
            x_try = x + step * dx
            theta_try = _theta_from_x(x_try)
            if np.min(theta_try) < -1e-6 or np.max(theta_try) > 1.0 + 1e-6:
                step *= 0.5
                continue
            y_try, int_try = _flow_map(theta_try, r1, r2, t1, t2, method=method,
                                       rtol=rtol, atol=atol)
            res_try = y_try[:4] - x_try
            if float(np.max(np.abs(res_try))) < residual_norm * (1.0 - 1e-4) or \
                    float(np.max(np.abs(res_try))) < tol:
                x = x_try
                y_end, integrals = y_try, int_try
                accepted = True
                break
            step *= 0.5
        if not accepted:
            # Take the full step anyway (allows crossing flat regions).
            x = x + dx
            theta = _theta_from_x(x)
            y_end, integrals = _flow_map(theta, r1, r2, t1, t2, method=method,
                                         rtol=rtol, atol=atol)

    theta0_final = _theta_from_x(x)
    periodicity_err = float(np.max(np.abs(y_end - theta0_final)))
    simplex_err = float(abs(np.sum(theta0_final) - 1.0))
    I_num, I_den, I_c1, I_c2, I_her = integrals
    FE = float(I_num / I_den) if I_den != 0 else float("nan")
    return {
        "T": float(T),
        "f_sw_Hz": float(1.0 / T),
        "eta1": float(eta1),
        "eta2": float(eta2),
        "delta": float(delta),
        "theta0": theta0_final.tolist(),
        "theta_end": y_end.tolist(),
        "periodicity_residual": periodicity_err,
        "simplex_error": simplex_err,
        "converged": bool(converged and periodicity_err < 1e-9),
        "iterations": iterations,
        "FE_CO2RR": FE,
        "Jc1_avg": float(I_c1 / T),
        "Jc2_avg": float(I_c2 / T),
        "Jher_avg": float(I_her / T),
        "D_avg": float(I_den / T),
        "num_electrons_avg": float(I_num / T),
        "integrals": {
            "num": float(I_num), "den": float(I_den),
            "c1": float(I_c1), "c2": float(I_c2), "her": float(I_her),
        },
    }


def verify_with_bdf(p: dict, eta1: float, eta2: float, delta: float, T: float,
                    theta0, rtol: float = 1e-10, atol: float = 1e-13) -> dict:
    """Independent BDF integration from a converged initial condition."""
    r1 = co2rr_rates_at(p, eta1)
    r2 = co2rr_rates_at(p, eta2)
    t1 = delta * T
    t2 = (1.0 - delta) * T
    theta0 = np.asarray(theta0, dtype=float)
    y_end, integrals = _flow_map(theta0, r1, r2, t1, t2, method="BDF",
                                 rtol=rtol, atol=atol)
    I_num, I_den = integrals[0], integrals[1]
    return {
        "periodicity_residual_bdf": float(np.max(np.abs(y_end - theta0))),
        "FE_CO2RR_bdf": float(I_num / I_den) if I_den != 0 else float("nan"),
        "Jc1_avg_bdf": float(integrals[2] / T),
        "Jc2_avg_bdf": float(integrals[3] / T),
        "Jher_avg_bdf": float(integrals[4] / T),
    }


def verify_with_radau(p: dict, eta1: float, eta2: float, delta: float, T: float,
                      theta0, rtol: float = 1e-11, atol: float = 1e-14) -> dict:
    """Independent Radau integration from a converged initial condition."""
    r1 = co2rr_rates_at(p, eta1)
    r2 = co2rr_rates_at(p, eta2)
    t1 = delta * T
    t2 = (1.0 - delta) * T
    theta0 = np.asarray(theta0, dtype=float)
    y_end, integrals = _flow_map(theta0, r1, r2, t1, t2, method="Radau",
                                 rtol=rtol, atol=atol)
    I_num, I_den = integrals[0], integrals[1]
    return {
        "periodicity_residual_radau": float(np.max(np.abs(y_end - theta0))),
        "FE_CO2RR_radau": float(I_num / I_den) if I_den != 0 else float("nan"),
    }


# ---------------------------------------------------------------------------
# Scans
# ---------------------------------------------------------------------------

def scan_frequency_duty(p: dict, eta1: float, eta2: float,
                        freqs, deltas, rtol: float = 1e-11, atol: float = 1e-14,
                        tol: float = 1e-11, progress=None) -> dict:
    """Scan frequency (Hz) and duty over the 5D CO2RR/HER periodic orbit.

    Returns absolute FE, gain relative to the static-window optimum, and
    periodic residuals for every grid point.  Warm starts are propagated
    along each duty row in frequency.
    """
    freqs = np.asarray(freqs, dtype=float)
    deltas = np.asarray(deltas, dtype=float)
    static = static_fe_window_max(p, eta1, eta2)
    FE_static_max = static["FE_static_max"]
    fast = fast_limit_fe(p, eta1, eta2, 0.5)
    FE_grid = np.full((len(deltas), len(freqs)), np.nan)
    gain_grid = np.full((len(deltas), len(freqs)), np.nan)
    res_grid = np.full((len(deltas), len(freqs)), np.nan)
    theta_guess = None
    max_res = 0.0
    for i, delta in enumerate(deltas):
        theta_guess = None
        for j, f in enumerate(freqs):
            T = 1.0 / f
            res = periodic_orbit_square(p, eta1, eta2, float(delta), T,
                                        theta_guess=theta_guess, rtol=rtol,
                                        atol=atol, tol=tol)
            theta_guess = np.array(res["theta0"])
            FE_grid[i, j] = res["FE_CO2RR"]
            gain_grid[i, j] = res["FE_CO2RR"] / FE_static_max
            res_grid[i, j] = res["periodicity_residual"]
            max_res = max(max_res, res["periodicity_residual"])
        if progress:
            progress(i + 1, len(deltas))
    idx = np.unravel_index(int(np.nanargmax(FE_grid)), FE_grid.shape)
    best = {
        "delta": float(deltas[idx[0]]),
        "f_sw_Hz": float(freqs[idx[1]]),
        "T": float(1.0 / freqs[idx[1]]),
        "FE_CO2RR": float(FE_grid[idx]),
        "gain_over_static_window_max": float(gain_grid[idx]),
        "periodicity_residual": float(res_grid[idx]),
    }
    return {
        "eta1": float(eta1), "eta2": float(eta2),
        "freqs_Hz": freqs.tolist(),
        "deltas": deltas.tolist(),
        "FE_grid": FE_grid.tolist(),
        "gain_grid": gain_grid.tolist(),
        "residual_grid": res_grid.tolist(),
        "FE_static_max_window": float(FE_static_max),
        "eta_static_max": float(static["eta_static_max"]),
        "FE_fast_at_delta_0p5": float(fast["FE_CO2RR"]),
        "FE_slow_at_delta_0p5": float(slow_limit_fe(p, eta1, eta2, 0.5)),
        "best_point": best,
        "max_periodicity_residual": float(max_res),
        "all_converged": bool(max_res < 1e-9),
    }


def scan_potential_windows(p: dict, eta_pairs, f_sw: float, delta: float,
                           rtol: float = 1e-11, atol: float = 1e-14,
                           tol: float = 1e-11) -> dict:
    """Scan (eta1, eta2) potential windows at fixed frequency and duty."""
    rows = []
    T = 1.0 / f_sw
    max_res = 0.0
    for (eta1, eta2) in eta_pairs:
        res = periodic_orbit_square(p, float(eta1), float(eta2), delta, T,
                                    rtol=rtol, atol=atol, tol=tol)
        static = static_fe_window_max(p, float(eta1), float(eta2), n=201)
        fast = fast_limit_fe(p, float(eta1), float(eta2), delta)
        slow = slow_limit_fe(p, float(eta1), float(eta2), delta)
        rows.append({
            "eta1": float(eta1), "eta2": float(eta2),
            "FE_periodic": float(res["FE_CO2RR"]),
            "FE_static_max_window": float(static["FE_static_max"]),
            "eta_static_max": float(static["eta_static_max"]),
            "FE_fast": float(fast["FE_CO2RR"]),
            "FE_slow": float(slow),
            "gain_over_static_window_max": float(res["FE_CO2RR"] / static["FE_static_max"]),
            "gain_over_fast": float(res["FE_CO2RR"] / fast["FE_CO2RR"]),
            "periodicity_residual": float(res["periodicity_residual"]),
        })
        max_res = max(max_res, res["periodicity_residual"])
    return {
        "f_sw_Hz": float(f_sw), "delta": float(delta), "T": float(T),
        "rows": rows,
        "max_periodicity_residual": float(max_res),
        "all_converged": bool(max_res < 1e-9),
    }


# ---------------------------------------------------------------------------
# Command-line entry point
# ---------------------------------------------------------------------------

def _default_output_dir() -> Path:
    return Path.cwd() / "exp_benchmark"


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(
        description="CO2RR/HER 5-species periodic shooting scan (Radau/BDF).")
    parser.add_argument("--output-dir", type=str, default=str(_default_output_dir()),
                        help="directory for JSON/CSV scan results")
    parser.add_argument("--n-freq", type=int, default=25,
                        help="number of log-spaced frequencies (default 25)")
    parser.add_argument("--n-duty", type=int, default=17,
                        help="number of duty points (default 17)")
    parser.add_argument("--f-min", type=float, default=1e-3)
    parser.add_argument("--f-max", type=float, default=1e3)
    parser.add_argument("--quick", action="store_true",
                        help="smaller grid for a quick self-check")
    args = parser.parse_args(argv)

    out_dir = Path(args.output_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    p = DEFAULT_CO2RR_PARAMS
    eta1, eta2 = DEFAULT_ETA1, DEFAULT_ETA2

    n_freq = 11 if args.quick else args.n_freq
    n_duty = 9 if args.quick else args.n_duty
    freqs = np.logspace(math.log10(args.f_min), math.log10(args.f_max), n_freq)
    deltas = np.linspace(0.1, 0.9, n_duty)

    print(f"CO2RR/HER periodic scan: {n_freq} freqs x {n_duty} duties "
          f"({args.f_min:g}-{args.f_max:g} Hz), eta1={eta1}, eta2={eta2}")
    scan = scan_frequency_duty(
        p, eta1, eta2, freqs, deltas,
        progress=lambda k, n: print(f"  duty row {k}/{n}", flush=True))
    scan["params"] = p
    scan["grid"] = {"n_freq": n_freq, "n_duty": n_duty,
                    "f_min": args.f_min, "f_max": args.f_max}

    # Validation checks: T -> 0 fast limit, T -> infinity slow limit, and
    # independent BDF verification of the best grid point.
    T_small = 1e-4 / max(freqs[-1], 1.0)
    res_small = periodic_orbit_square(p, eta1, eta2, 0.5, 1e-6)
    fast_05 = fast_limit_fe(p, eta1, eta2, 0.5)
    res_large = periodic_orbit_square(p, eta1, eta2, 0.5, 1e6)
    slow_05 = slow_limit_fe(p, eta1, eta2, 0.5)
    best = scan["best_point"]
    best_res = periodic_orbit_square(p, eta1, eta2, best["delta"], best["T"])
    bdf = verify_with_bdf(p, eta1, eta2, best["delta"], best["T"], best_res["theta0"])
    radau = verify_with_radau(p, eta1, eta2, best["delta"], best["T"], best_res["theta0"])
    # Independent BDF grid cross-check on a small subgrid.
    bdf_sub = []
    bdf_sub_max_res = 0.0
    for d in (0.3, 0.5, 0.7):
        for f in (1e-2, 1.0, 1e2):
            r0 = periodic_orbit_square(p, eta1, eta2, d, 1.0 / f)
            b = verify_with_bdf(p, eta1, eta2, d, 1.0 / f, r0["theta0"])
            bdf_sub_max_res = max(bdf_sub_max_res, b["periodicity_residual_bdf"])
            bdf_sub.append({
                "delta": d, "f_sw_Hz": f,
                "FE_lsoda": float(r0["FE_CO2RR"]),
                "FE_bdf": float(b["FE_CO2RR_bdf"]),
                "abs_diff": float(abs(r0["FE_CO2RR"] - b["FE_CO2RR_bdf"])),
                "periodicity_residual_lsoda": float(r0["periodicity_residual"]),
                "periodicity_residual_bdf": float(b["periodicity_residual_bdf"]),
            })
    validation = {
        "fast_limit_T_1e-6": {
            "FE_periodic": float(res_small["FE_CO2RR"]),
            "FE_fast_closed_form": float(fast_05["FE_CO2RR"]),
            "abs_diff": float(abs(res_small["FE_CO2RR"] - fast_05["FE_CO2RR"])),
            "periodicity_residual": float(res_small["periodicity_residual"]),
        },
        "slow_limit_T_1e6": {
            "FE_periodic": float(res_large["FE_CO2RR"]),
            "FE_slow_closed_form": float(slow_05),
            "abs_diff": float(abs(res_large["FE_CO2RR"] - slow_05)),
            "periodicity_residual": float(res_large["periodicity_residual"]),
        },
        "best_point_bdf": {
            "FE_lsoda": float(best_res["FE_CO2RR"]),
            "FE_bdf": float(bdf["FE_CO2RR_bdf"]),
            "abs_diff": float(abs(best_res["FE_CO2RR"] - bdf["FE_CO2RR_bdf"])),
            "periodicity_residual_bdf": float(bdf["periodicity_residual_bdf"]),
        },
        "best_point_radau": {
            "FE_lsoda": float(best_res["FE_CO2RR"]),
            "FE_radau": float(radau["FE_CO2RR_radau"]),
            "abs_diff": float(abs(best_res["FE_CO2RR"] - radau["FE_CO2RR_radau"])),
            "periodicity_residual_radau": float(radau["periodicity_residual_radau"]),
        },
        "bdf_subgrid_check": {
            "rows": bdf_sub,
            "max_periodicity_residual_bdf": float(bdf_sub_max_res),
            "all_bdf_residuals_below_1e-9": bool(bdf_sub_max_res < 1e-9),
        },
    }
    scan["validation"] = validation

    # Potential-window scan at the best finite frequency and at 0.5 duty.
    eta_pairs = []
    for e1 in np.linspace(0.05, 0.17, 5):
        for e2 in np.linspace(0.20, 0.32, 5):
            eta_pairs.append((float(e1), float(e2)))
    win_scan = scan_potential_windows(p, eta_pairs, best["f_sw_Hz"], best["delta"])
    win_scan["note"] = ("(eta1, eta2) grid at the best frequency/duty; "
                        "gain_over_fast > 1 flags finite-frequency amplification "
                        "beyond the fast limit for that window.")
    scan["potential_window_scan"] = win_scan

    # Finite-frequency amplification check: compare best grid FE with the
    # fast limit at the same duty.
    fast_at_best = fast_limit_fe(p, eta1, eta2, best["delta"])["FE_CO2RR"]
    slow_at_best = slow_limit_fe(p, eta1, eta2, best["delta"])
    scan["finite_frequency_check"] = {
        "best_delta": best["delta"],
        "best_f_sw_Hz": best["f_sw_Hz"],
        "FE_best": best["FE_CO2RR"],
        "FE_fast_at_best_duty": float(fast_at_best),
        "FE_slow_at_best_duty": float(slow_at_best),
        "FE_static_window_max": float(scan["FE_static_max_window"]),
        "exceeds_fast_limit_at_best_duty": bool(best["FE_CO2RR"] > fast_at_best * (1 + 1e-6)),
        "exceeds_static_window_max": bool(best["FE_CO2RR"] > scan["FE_static_max_window"] * (1 + 1e-9)),
        "ratio_best_over_fast": float(best["FE_CO2RR"] / fast_at_best),
    }

    with open(out_dir / "co2rr_periodic_scan.json", "w", encoding="utf-8") as fh:
        json.dump(scan, fh, indent=2)
    with open(out_dir / "co2rr_periodic_scan.csv", "w", newline="", encoding="utf-8") as fh:
        w = csv.writer(fh)
        w.writerow(["delta", "f_sw_Hz", "T", "FE_CO2RR", "gain_over_static_max",
                    "periodicity_residual"])
        for i, delta in enumerate(scan["deltas"]):
            for j, f in enumerate(scan["freqs_Hz"]):
                w.writerow([f"{delta:.6g}", f"{f:.6e}", f"{1.0/f:.6e}",
                            f"{scan['FE_grid'][i][j]:.10e}",
                            f"{scan['gain_grid'][i][j]:.10e}",
                            f"{scan['residual_grid'][i][j]:.3e}"])

    print("best point:", scan["best_point"])
    print("finite-frequency check:", scan["finite_frequency_check"])
    print("validation:", json.dumps(validation, indent=2))
    print("max periodic residual:", scan["max_periodicity_residual"])
    print("wrote", out_dir / "co2rr_periodic_scan.json")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
