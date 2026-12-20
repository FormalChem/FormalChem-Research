"""Step 1 Diagnostic: Test P1 + P2 (+ P3) PSD angular elimination on Li5."""
import json
import math
import time
from fractions import Fraction as Q
from pathlib import Path

import numpy as np
from scipy.optimize import minimize, minimize_scalar

# Load Probe-1 Li5 parameters
PROBE1 = Path(__file__).resolve().parent.parent / "he_li_dianion"
import sys
sys.path.insert(0, str(PROBE1))
import li5_radial as li

BETA = float(li.BETA)
THETA = float(li.THETA)
RAMP = float(li.RAMP)
B_ARR = np.array([float(x) for x in li.B])
D_ARR = np.array([float(x) for x in li.D])
RATE_ARR = np.array([float(x) for x in li.RATE])
KN = np.array([float(x) for x in li.KN])
FIELD = np.array([float(x) for x in li.FIELD])
TARGET = float(li.GEOMETRY_TARGET)
Z = 3
N = 5
II, JJ = np.triu_indices(N, 1)


def screen_val(r):
    return np.interp(r, KN, FIELD)


def moment_val(r_sorted, sharp=False):
    q = r_sorted[:2]
    if sharp:
        val = np.maximum(q - B_ARR, 0.0) ** 2 - (q >= B_ARR).astype(float) / (2.0 * D_ARR)
    else:
        val = np.maximum(q - B_ARR, 0.0) ** 2 - np.clip((q - B_ARR + RAMP) / RAMP, 0.0, 1.0) / (2.0 * D_ARR)
    return float(val @ RATE_ARR)


def radial_base(r, sharp=False):
    r_s = np.sort(r)
    return float(-Z * np.sum(r) - np.sum(screen_val(r)) + moment_val(r_s, sharp=sharp))


def probe1_K(r):
    a, b = r[II], r[JJ]
    A = a * a + b * b
    H = 1.0 + 1.0 / (a * a) + 1.0 / (b * b)
    rate = (A + 2.0) * a * b / (2.0 * THETA * (A ** 1.5) * H)
    k = 0.85 * rate / (0.85 + rate)
    K = np.zeros((N, N))
    K[II, JJ] = K[JJ, II] = k
    return K


def true_3d_min(r, K, restarts=16, rng=None):
    """Find 3D angular minimum at fixed radii r and fixed Barta matrix K."""
    if rng is None:
        rng = np.random.default_rng(42)
    a, b = r[II], r[JJ]
    A = a * a + b * b
    numer = A + BETA
    gap = (a - b) ** 2
    prod = a * b
    c = 0.5 * THETA * (1.0 + BETA / (r * r))

    def obj(x):
        w = x.reshape(N, 3)
        norm = np.linalg.norm(w, axis=1)
        u = w / norm[:, None]
        z = np.clip(np.sum(u[II] * u[JJ], axis=1), -1.0, 1.0)
        d = np.sqrt(np.maximum(1e-24, gap + 2.0 * prod * (1.0 - z)))
        rep = float(numer @ (1.0 / d))
        S = K @ u
        t = np.sum(S * u, axis=1)
        prof = 2.0 * t + np.sum(S * S, axis=1) - t * t
        ang = -float(c @ prof)

        # Gradient wrt u
        dot_grad = numer * prod / (d ** 3)
        grad_u = np.zeros_like(u)
        np.add.at(grad_u, II, dot_grad[:, None] * u[JJ])
        np.add.at(grad_u, JJ, dot_grad[:, None] * u[II])
        ct = c * (2.0 - 2.0 * t)
        grad_u -= ct[:, None] * S + K @ (ct[:, None] * u) + 2.0 * K @ (c[:, None] * S)
        grad_w = (grad_u - u * np.sum(u * grad_u, axis=1)[:, None]) / norm[:, None]
        return rep + ang, grad_w.ravel()

    tri = np.array([[1.0, 0, 0], [-0.5, math.sqrt(0.75), 0], [-0.5, -math.sqrt(0.75), 0]])
    tbp = np.vstack([tri, [[0, 0, 1.0], [0, 0, -1.0]]])
    sqp = np.array([[1, 0, -0.2], [0, 1, -0.2], [-1, 0, -0.2], [0, -1, -0.2], [0, 0, 1.0]])
    starts = [tbp, sqp]
    for _ in range(restarts):
        starts.append(rng.normal(size=(N, 3)))
    best_val = 1e30
    best_u = None
    for s in starts:
        sol = minimize(obj, s.ravel(), jac=True, method="L-BFGS-B",
                       options={"maxiter": 200, "ftol": 1e-13, "gtol": 1e-8})
        if sol.fun < best_val:
            best_val = sol.fun
            w = sol.x.reshape(N, 3)
            best_u = w / np.linalg.norm(w, axis=1)[:, None]
    S = K @ best_u
    t_opt = np.sum(S * best_u, axis=1)
    return best_val, best_u, t_opt


def exact_pair_min(ri, rj, lin_coef, quad_coef, oct_coef=0.0):
    """Exact minimum on t in [-1, 1] of:
       (ri^2 + rj^2 + BETA)/sqrt(ri^2 + rj^2 - 2*ri*rj*t)
       + lin_coef * t - quad_coef * (3*t^2 - 1) - oct_coef * (5*t^3 - 3*t)
    """
    A = ri * ri + rj * rj
    num = A + BETA
    p2 = 2.0 * ri * rj

    def f(t):
        d = math.sqrt(max(1e-30, A - p2 * t))
        val = num / d + lin_coef * t - quad_coef * (3.0 * t * t - 1.0)
        if oct_coef != 0.0:
            val -= oct_coef * (5.0 * t * t * t - 3.0 * t)
        return val

    # Dense grid + local refinement around all local minima
    ts = np.linspace(-1.0, 1.0, 201)
    ds = np.sqrt(np.maximum(1e-30, A - p2 * ts))
    vals = num / ds + lin_coef * ts - quad_coef * (3.0 * ts * ts - 1.0)
    if oct_coef != 0.0:
        vals -= oct_coef * (5.0 * ts ** 3 - 3.0 * ts)

    best = min(float(vals[0]), float(vals[-1]))
    # Check all interior local minima on grid
    for idx in range(1, len(ts) - 1):
        if vals[idx] <= vals[idx - 1] and vals[idx] <= vals[idx + 1]:
            lo, hi = ts[idx - 1], ts[idx + 1]
            res = minimize_scalar(f, bounds=(lo, hi), method="bounded", options={"xatol": 1e-13})
            if res.fun < best:
                best = float(res.fun)
    # Also check near boundaries
    for lo, hi in [(-1.0, ts[1]), (ts[-2], 1.0)]:
        res = minimize_scalar(f, bounds=(lo, hi), method="bounded", options={"xatol": 1e-13})
        if res.fun < best:
            best = float(res.fun)
    return best


def dual_psd_bound(r, K, use_p2=True, use_p3=False, s_lin=None):
    """Optimize P1 (+ P2 + P3) PSD dual bound for fixed radii r and Barta matrix K.
    Uses linearized t_i^2 >= 2*s_i*t_i - s_i^2 where s_lin is optimized (or fixed).
    """
    a, b = r[II], r[JJ]
    A_r = a * a + b * b
    numer = A_r + BETA
    p2_r = 2.0 * a * b
    c = 0.5 * THETA * (1.0 + BETA / (r * r))

    # Constant from -c_i * sum_{j!=i} K_{ij}^2
    const_barta_fixed = -float(np.sum(c[:, None] * (K * K)))
    # Linear Barta coef gamma_{ij} without s_lin:
    # From -2*c_i*K_{ij}*t_{ij} and -c_k*K_{ki}*K_{kj}*t_{ij}
    gamma_base = np.zeros(len(II))
    for idx, (i, j) in enumerate(zip(II, JJ)):
        g = -2.0 * (c[i] + c[j]) * K[i, j]
        # sum_{m != i, j} c_m K_{mi} K_{mj}
        other = 0.0
        for m in range(N):
            if m != i and m != j:
                other += c[m] * K[m, i] * K[m, j]
        g -= 2.0 * other
        gamma_base[idx] = g

    # Chebyshev grid on [-1, 1] for smooth softmin optimization
    M_grid = 121
    theta_g = np.linspace(0, math.pi, M_grid)
    t_grid = -np.cos(theta_g)  # [-1, 1]
    t2_grid = 3.0 * t_grid * t_grid - 1.0  # 2*P2(t)
    t3_grid = 5.0 * t_grid ** 3 - 3.0 * t_grid  # 2*P3(t)
    # Precompute f_{ij}(t_grid): shape (10, M_grid)
    d_grid = np.sqrt(np.maximum(1e-24, A_r[:, None] - p2_r[:, None] * t_grid[None, :]))
    f_grid = numer[:, None] / d_grid

    # Parameter packing: U (5x5), optionally V (5x5), optionally W (5x5), optionally s (5,)
    # To keep it simple and full rank, use 5x5 matrices U, V, W (25 vars each) + s (5 vars)
    n_blocks = 1 + int(use_p2) + int(use_p3)
    opt_s = (s_lin is None)

    def unpack(x):
        pos = 0
        U = x[pos:pos + 25].reshape(5, 5); pos += 25
        A_mat = U.T @ U
        B_mat = None
        if use_p2:
            V = x[pos:pos + 25].reshape(5, 5); pos += 25
            B_mat = V.T @ V
        C_mat = None
        if use_p3:
            W = x[pos:pos + 25].reshape(5, 5); pos += 25
            C_mat = W.T @ W
        if opt_s:
            s = x[pos:pos + 5]
        else:
            s = s_lin
        return U, A_mat, (V if use_p2 else None), B_mat, (W if use_p3 else None), C_mat, s

    def smooth_obj(x, tau):
        U, A_mat, V, B_mat, W, C_mat, s = unpack(x)
        # gamma with s: +2*(c_i*s_i + c_j*s_j)*K_{ij}
        gamma = gamma_base + 2.0 * (c[II] * s[II] + c[JJ] * s[JJ]) * K[II, JJ]
        const = const_barta_fixed - float(c @ (s * s)) - np.trace(A_mat)
        lin = gamma - 2.0 * A_mat[II, JJ]
        phi = f_grid + lin[:, None] * t_grid[None, :]
        if use_p2:
            const -= np.trace(B_mat)
            phi = phi - B_mat[II, JJ][:, None] * t2_grid[None, :]
        if use_p3:
            const -= np.trace(C_mat)
            phi = phi - C_mat[II, JJ][:, None] * t3_grid[None, :]

        # Softmin along axis=1
        m = np.min(phi, axis=1, keepdims=True)
        ex = np.exp(-tau * (phi - m))
        Z_ex = np.sum(ex, axis=1, keepdims=True)
        softmin = m[:, 0] - np.log(Z_ex[:, 0]) / tau
        val = const + float(np.sum(softmin))

        # Weights p_{pair, g}
        p = ex / Z_ex
        et = p @ t_grid       # E[t] per pair
        et2 = p @ t2_grid     # E[3t^2-1] per pair
        et3 = p @ t3_grid     # E[5t^3-3t] per pair

        # Gradient wrt A_mat: d/dA_ii = -1, d/dA_ij (i!=j) = -et_{ij}
        G_A = -np.eye(N)
        G_A[II, JJ] = -et
        G_A[JJ, II] = -et
        grad_U = 2.0 * U @ G_A
        grads = [grad_U.ravel()]

        if use_p2:
            G_B = -np.eye(N)
            G_B[II, JJ] = -0.5 * et2
            G_B[JJ, II] = -0.5 * et2
            grad_V = 2.0 * V @ G_B
            grads.append(grad_V.ravel())

        if use_p3:
            G_C = -np.eye(N)
            G_C[II, JJ] = -0.5 * et3
            G_C[JJ, II] = -0.5 * et3
            grad_W = 2.0 * W @ G_C
            grads.append(grad_W.ravel())

        if opt_s:
            grad_s = -2.0 * c * s
            np.add.at(grad_s, II, 2.0 * c[II] * K[II, JJ] * et)
            np.add.at(grad_s, JJ, 2.0 * c[JJ] * K[II, JJ] * et)
            grads.append(grad_s)

        return -val, -np.concatenate(grads)

    # Initialize
    rng = np.random.default_rng(123)
    x0_parts = [0.5 * np.eye(5) + 0.05 * rng.normal(size=(5, 5))]
    if use_p2:
        x0_parts.append(0.3 * np.eye(5) + 0.05 * rng.normal(size=(5, 5)))
    if use_p3:
        x0_parts.append(0.1 * np.eye(5) + 0.02 * rng.normal(size=(5, 5)))
    if opt_s:
        x0_parts.append(np.full(5, -0.5))
    x = np.concatenate([p.ravel() for p in x0_parts])

    for tau in (5.0, 25.0, 120.0, 600.0, 2500.0):
        sol = minimize(smooth_obj, x, args=(tau,), jac=True, method="L-BFGS-B",
                       options={"maxiter": 250, "ftol": 1e-13, "gtol": 1e-8})
        x = sol.x

    # Evaluate EXACT lower bound using exact 1D pair minimization
    _, A_mat, _, B_mat, _, C_mat, s = unpack(x)
    gamma = gamma_base + 2.0 * (c[II] * s[II] + c[JJ] * s[JJ]) * K[II, JJ]
    const = const_barta_fixed - float(c @ (s * s)) - float(np.trace(A_mat))
    if use_p2:
        const -= float(np.trace(B_mat))
    if use_p3:
        const -= float(np.trace(C_mat))

    pair_sum = 0.0
    for idx, (i, j) in enumerate(zip(II, JJ)):
        lin = float(gamma[idx] - 2.0 * A_mat[i, j])
        qc = float(B_mat[i, j]) if use_p2 else 0.0
        oc = float(C_mat[i, j]) if use_p3 else 0.0
        pair_sum += exact_pair_min(float(r[i]), float(r[j]), lin, qc, oc)

    return const + pair_sum, A_mat, B_mat, C_mat, s


def main():
    t0 = time.monotonic()
    cases = [
        ("5D_orth_ce", [0.779, 0.779, 0.779, 0.779, 0.991]),
        ("4D_simplex_ce", [0.9, 0.9, 0.9, 0.9, 0.9]),
        ("probe1_3d_worst", [4.44131, 4.44131, 150.6728, 150.9444, 150.9482]),
        ("equi_0.5", [0.5] * 5),
        ("equi_0.75", [0.75] * 5),
        ("equi_0.82", [0.82] * 5),
        ("equi_1.0", [1.0] * 5),
        ("equi_1.3", [1.3] * 5),
        ("equi_2.0", [2.0] * 5),
        ("1in_4out_0.3_1.5", [0.3, 1.5, 1.5, 1.5, 1.5]),
        ("2in_3out_0.5_2.0", [0.5, 0.5, 2.0, 2.0, 2.0]),
        ("2in_3out_1.0_5.0", [1.0, 1.0, 5.0, 5.0, 5.0]),
        ("3in_2out_0.6_3.0", [0.6, 0.6, 0.6, 3.0, 3.0]),
        ("4in_1out_0.75_2.0", [0.75, 0.75, 0.75, 0.75, 2.0]),
    ]

    # Also load distinct low witnesses from li5_3d_recheck.json and li5_gram_relaxed.json
    for fname, tag in [("li5_3d_recheck.json", "3d_w"), ("li5_gram_relaxed.json", "5d_w")]:
        p = PROBE1 / fname
        if p.exists():
            data = json.loads(p.read_text())
            seen = []
            for idx, w in enumerate(data.get("low_witnesses", [])):
                rs = sorted(np.exp(w["x"][:5]).tolist())
                if all(max(abs(a - b) / (1 + a) for a, b in zip(rs, old)) > 0.08 for old in seen):
                    seen.append(rs)
                    cases.append((f"{tag}_{len(seen)}", rs))
                if len(seen) >= 5:
                    break

    results = []
    print(f"{'Case':<22} {'3D_min':>10} {'P1_only':>10} {'P1+P2':>10} {'P1+P2+P3':>10} {'Gap(P1+P2)':>11} {'Target':>8}")
    print("-" * 88)
    for name, r_list in cases:
        r = np.array(r_list, dtype=float)
        K = probe1_K(r)
        rb = radial_base(r, sharp=False)
        v3d, u3d, t3d = true_3d_min(r, K)
        b_p1, _, _, _, _ = dual_psd_bound(r, K, use_p2=False, use_p3=False)
        b_p12, _, _, _, _ = dual_psd_bound(r, K, use_p2=True, use_p3=False)
        b_p123, _, _, _, _ = dual_psd_bound(r, K, use_p2=True, use_p3=True)
        tot_3d = rb + v3d
        tot_p1 = rb + b_p1
        tot_p12 = rb + b_p12
        tot_p123 = rb + b_p123
        print(f"{name:<22} {tot_3d:10.5f} {tot_p1:10.5f} {tot_p12:10.5f} {tot_p123:10.5f} {tot_p12 - TARGET:+11.5f} {TARGET:8.2f}", flush=True)
        results.append(dict(
            name=name, radii=r_list, target=TARGET,
            true_3d=tot_3d, p1_only=tot_p1, p1_p2=tot_p12, p1_p2_p3=tot_p123,
            slack_p1=tot_p1 - TARGET, slack_p12=tot_p12 - TARGET, slack_p123=tot_p123 - TARGET,
            gap_3d_vs_p12=tot_3d - tot_p12,
        ))
    out = Path(__file__).parent / "diag_p2_results.json"
    out.write_text(json.dumps(dict(seconds=time.monotonic() - t0, results=results), indent=2) + "\n")
    print(f"\nDone in {time.monotonic() - t0:.2f}s. Saved to {out}")


if __name__ == "__main__":
    main()
