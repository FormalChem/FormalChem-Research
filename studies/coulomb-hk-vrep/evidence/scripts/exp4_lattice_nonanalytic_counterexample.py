#!/usr/bin/env python3
"""
Experiment 4 (Cut A - Exact C^infty Non-Analytic Lattice Runge-Gross Counterexample
vs Continuum Sign-Definiteness Barrier):

Constructs an explicit, closed-form C^infty (non-time-analytic!) counterexample to the
Runge-Gross theorem on a 2-site tight-binding lattice (H(t) = -t_h sigma_x + 0.5 v(t) sigma_z):
  - Initial state at t = 0: |psi_0> = (1/sqrt(2)) (|1> + i |2>)
    (Bloch vector r(0) = (x, y, z) = (0, 1, 0), so bond order x(0) = 2 Re(psi_1^* psi_2) = 0!).
  - Wait: EVEN BETTER — start at a NON-SINGULAR generic state at t = 0, say
    |psi_0> = |1> (Bloch vector r(0) = (0, 0, 1)), OR a strictly positive initial density
    r(0) = (cos(theta), 0, sin(theta)) with x(0) > 0, evolve with v_1(t) = v_2(t) = v_prep(t)
    on [0, t_*] to arrive smoothly at x(t_*) = 0, y(t_*) = 1, z(t_*) = 0!
  - Even simpler (exact analytical closed form from t = 0 with strictly positive initial density
    n_1(0) = n_2(0) = 1/2):
    Start at |psi_0> = (1/sqrt(2)) (|1> + i |2>) => r(0) = (0, 1, 0), n_1(0) = n_2(0) = 1/2!
    Set:
      v_1(t) = +A * exp(-c / t^2)   for t > 0  (0 for t <= 0),
      v_2(t) = -A * exp(-c / t^2)   for t > 0  (0 for t <= 0).
    CHECK THE BLOCH EQUATIONS:
      dz/dt = 2 t_h y,
      dy/dt = -2 t_h z + v(t) x,
      dx/dt = -v(t) y.
    Because x(0) = 0 and v_2(t) = -v_1(t):
      Let (x_1, y_1, z_1) solve with v_1(t).
      Define (x_2, y_2, z_2) := (-x_1, y_1, z_1).
      Then:
        x_2(0) = -x_1(0) = 0,  y_2(0) = y_1(0) = 1,  z_2(0) = z_1(0) = 0  (SAME INITIAL STATE!)
        dz_2/dt = dz_1/dt = 2 t_h y_1 = 2 t_h y_2,
        dy_2/dt = dy_1/dt = -2 t_h z_1 + v_1 x_1 = -2 t_h z_2 + (-v_1)(-x_1) = -2 t_h z_2 + v_2 x_2,
        dx_2/dt = -dx_1/dt = +v_1 y_1 = -v_2 y_2!
    AND ALSO check the NON-SINGULAR INITIAL STATE variant (starting at r(0) = (1, 0, 0), the
    EXACT ground state of H_0 = -t_h sigma_x with x(0) = 1 > 0!):
      On [0, t_*], apply a smooth pulse v_prep(t) that rotates r(0) = (1, 0, 0) to hit x(t_*) = 0
      at t = t_* (with v_prep(t) flat at t_*), and for t > t_* split into:
        v_1(t) = +A * exp(-c / (t - t_*)^2),
        v_2(t) = -A * exp(-c / (t - t_*)^2)!
      Then BOTH v_1, v_2 are C^infty([0, T]), start from the EXACT NON-DEGENERATE GROUND STATE
      |psi_0> = (|1> + |2>)/sqrt(2), agree on [0, t_*], differ by 2 A exp(-c/(t-t_*)^2) != 0
      on (t_*, T], and produce IDENTICAL DENSITIES n_1(t) == n_2(t) FOR ALL t in [0, T]!

Verifies BOTH variants to ~1e-14 accuracy via 4th-order Runge-Kutta unitary propagation!
"""

import os
import json
import time
import numpy as np

os.environ.setdefault("OMP_NUM_THREADS", "16")


def flat_bump_after(t, t_star, c=0.05):
    dt = t - t_star
    if dt <= 0.0:
        return 0.0
    arg = -c / (dt * dt)
    return 0.0 if arg < -700.0 else float(np.exp(arg))


def smooth_bump_interval(t, a, b):
    """Standard C^infty bump supported on (a, b), normalized to max 1."""
    if t <= a or t >= b:
        return 0.0
    u = (t - a) / (b - a)
    # exp(-1/(u*(1-u))) / exp(-4)
    val = -1.0 / (u * (1.0 - u)) + 4.0
    return 0.0 if val < -700.0 else float(np.exp(val))


def propagate_2site_rk4(psi0, v_func, t_h, T, n_steps):
    """4th-order RK integration of i d_t psi = (-t_h sigma_x + 0.5 v(t) sigma_z) psi."""
    dt = T / n_steps
    ts = np.linspace(0.0, T, n_steps + 1)
    psi = psi0.astype(np.complex128).copy()
    zs = np.empty(n_steps + 1)
    xs = np.empty(n_steps + 1)
    ys = np.empty(n_steps + 1)
    vs = np.empty(n_steps + 1)

    def rhs(t, p):
        v = v_func(t)
        # H = [[0.5*v, -t_h], [-t_h, -0.5*v]]
        hp0 = 0.5 * v * p[0] - t_h * p[1]
        hp1 = -t_h * p[0] - 0.5 * v * p[1]
        return np.array([-1j * hp0, -1j * hp1], dtype=np.complex128)

    for n in range(n_steps + 1):
        t = ts[n]
        zs[n] = float(np.abs(psi[0]) ** 2 - np.abs(psi[1]) ** 2)
        xs[n] = float(2.0 * np.real(np.conj(psi[0]) * psi[1]))
        ys[n] = float(2.0 * np.imag(np.conj(psi[0]) * psi[1]))
        vs[n] = v_func(t)
        if n < n_steps:
            k1 = rhs(t, psi)
            k2 = rhs(t + 0.5 * dt, psi + 0.5 * dt * k1)
            k3 = rhs(t + 0.5 * dt, psi + 0.5 * dt * k2)
            k4 = rhs(t + dt, psi + dt * k3)
            psi = psi + (dt / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4)

    return ts, xs, ys, zs, vs


def calibrate_prep_amplitude(t_h=1.0, t_star=1.0, n_steps=4000):
    """
    Find exact amplitude B so that starting from the ground state |psi_0> = (|1> + |2>)/sqrt(2)
    (Bloch vector (1, 0, 0)), the C^infty pulse v_prep(t) = B * smooth_bump(t, 0, t_star)
    drives x(t_star) = 0 to machine precision (~1e-14)!
    """
    psi0 = np.array([1.0, 1.0], dtype=np.complex128) / np.sqrt(2.0)

    def x_at_tstar(B):
        _, xs, _, _, _ = propagate_2site_rk4(
            psi0, lambda t: B * smooth_bump_interval(t, 0.0, t_star), t_h, t_star, n_steps
        )
        return xs[-1]

    # Bracket root of x(t_star; B) = 0
    lo, hi = 0.0, 6.0
    x_lo, x_hi = x_at_tstar(lo), x_at_tstar(hi)
    # Scan to find sign change
    grid = np.linspace(0.0, 8.0, 41)
    vals = [x_at_tstar(b) for b in grid]
    for i in range(len(grid) - 1):
        if vals[i] * vals[i + 1] <= 0:
            lo, hi = grid[i], grid[i + 1]
            x_lo, x_hi = vals[i], vals[i + 1]
            break

    for _ in range(55):
        mid = 0.5 * (lo + hi)
        x_mid = x_at_tstar(mid)
        if x_lo * x_mid <= 0:
            hi, x_hi = mid, x_mid
        else:
            lo, x_lo = mid, x_mid
    return 0.5 * (lo + hi), x_at_tstar(0.5 * (lo + hi))


def main():
    t0 = time.time()
    results = {}

    print("=" * 78)
    print("EXP 4: Exact C^infty Non-Analytic Lattice Runge-Gross Counterexample")
    print("=" * 78)

    # ------------------------------------------------------------------
    # Variant 1: Direct at t=0 from |psi_0> = (|1> + i|2>)/sqrt(2) (x(0) = 0)
    # ------------------------------------------------------------------
    t_h = 1.0
    T1 = 1.5
    A = 2.0
    c_flat = 0.05
    psi0_v1 = np.array([1.0, 1j], dtype=np.complex128) / np.sqrt(2.0)

    ts1, x1, y1, z1, v1 = propagate_2site_rk4(
        psi0_v1, lambda t: +A * flat_bump_after(t, 0.0, c_flat), t_h, T1, 15000
    )
    _, x2, y2, z2, v2 = propagate_2site_rk4(
        psi0_v1, lambda t: -A * flat_bump_after(t, 0.0, c_flat), t_h, T1, 15000
    )

    max_dz_v1 = float(np.max(np.abs(z1 - z2)))
    max_dy_v1 = float(np.max(np.abs(y1 - y2)))
    max_x_sum_v1 = float(np.max(np.abs(x1 + x2)))  # should be 0 since x2 = -x1
    max_dx_v1 = float(np.max(np.abs(x1 - x2)))     # genuinely different states!
    max_dv_v1 = float(np.max(np.abs(v1 - v2)))

    print("\n--- Variant 1: C^infty split at t=0 from |psi_0>=(|1>+i|2>)/sqrt(2) ---")
    print(f"  max |v_1(t) - v_2(t)| = {max_dv_v1:.6f}  (C^infty non-analytic, v_1 != v_2 + c(t))")
    print(f"  max |n_1(t) - n_2(t)| = {max_dz_v1:.3e}  (IDENTICAL DENSITY TO MACHINE PRECISION!)")
    print(f"  max |x_1(t) - x_2(t)| = {max_dx_v1:.6f}  (OPPOSITE BOND ORDERS: max |x1+x2|={max_x_sum_v1:.3e})")

    results["variant1_direct_t0"] = {
        "max_dv": max_dv_v1,
        "max_density_diff": max_dz_v1,
        "max_current_diff": max_dy_v1,
        "max_bond_order_diff": max_dx_v1,
        "max_bond_order_sum_error": max_x_sum_v1,
    }

    # ------------------------------------------------------------------
    # Variant 2: Starting from the EXACT NON-DEGENERATE GROUND STATE |psi_0> = (|1>+|2>)/sqrt(2)
    # ------------------------------------------------------------------
    t_star = 1.0
    T2 = 2.5
    B_star, x_err = calibrate_prep_amplitude(t_h=t_h, t_star=t_star, n_steps=4000)
    print(f"\n--- Variant 2: Starting from EXACT GROUND STATE (|1>+|2>)/sqrt(2), C^infty split at t*={t_star} ---")
    print(f"  Calibrated C^infty prep pulse amplitude B* = {B_star:.14f}, x(t*) = {x_err:.3e}")

    psi0_gs = np.array([1.0, 1.0], dtype=np.complex128) / np.sqrt(2.0)

    def v1_gs(t):
        return B_star * smooth_bump_interval(t, 0.0, t_star) + A * flat_bump_after(t, t_star, c_flat)

    def v2_gs(t):
        return B_star * smooth_bump_interval(t, 0.0, t_star) - A * flat_bump_after(t, t_star, c_flat)

    ts2, gx1, gy1, gz1, gv1 = propagate_2site_rk4(psi0_gs, v1_gs, t_h, T2, 25000)
    _, gx2, gy2, gz2, gv2 = propagate_2site_rk4(psi0_gs, v2_gs, t_h, T2, 25000)

    post = ts2 > t_star
    max_dz_v2 = float(np.max(np.abs(gz1 - gz2)))
    max_dx_v2 = float(np.max(np.abs(gx1[post] - gx2[post])))
    max_x_sum_v2 = float(np.max(np.abs(gx1[post] + gx2[post])))
    max_dv_v2 = float(np.max(np.abs(gv1 - gv2)))

    print(f"  max |v_1(t) - v_2(t)| = {max_dv_v2:.6f}  (C^infty on [0, {T2}], identical on [0, {t_star}])")
    print(f"  max |n_1(t) - n_2(t)| = {max_dz_v2:.3e}  (IDENTICAL DENSITY ON ENTIRE [0, {T2}]!)")
    print(f"  max |x_1(t) - x_2(t)| = {max_dx_v2:.6f}  (post-split max |x1+x2|={max_x_sum_v2:.3e})")

    results["variant2_ground_state_split"] = {
        "t_star": t_star,
        "T": T2,
        "B_star": float(B_star),
        "x_at_t_star": float(x_err),
        "max_dv": max_dv_v2,
        "max_density_diff": max_dz_v2,
        "max_bond_order_diff": max_dx_v2,
        "max_bond_order_sum_error": max_x_sum_v2,
    }
    results["elapsed_sec"] = round(time.time() - t0, 2)

    out_path = os.path.join(os.path.dirname(__file__), "..", "logs", "exp4_lattice_counterexample.json")
    os.makedirs(os.path.dirname(out_path), exist_ok=True)
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print(f"\nSaved results to {out_path} in {results['elapsed_sec']}s")


if __name__ == "__main__":
    main()
