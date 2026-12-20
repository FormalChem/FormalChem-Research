"""Exact-rational 5-radius geometry certifier for Li2- (Z=3, N=5) with constant-c_lo Barta + P1+P2 PSD + integer Bernstein.

Tiers (all 100% exact rational in replay, zero numpy/scipy/float):
  - Tier 1 ('outer'): OUTER_C = 15/13 on outer 3 pairs + convex triangle tangents on remaining 7
  - Tier 2 ('triangle'): convex triangle tangents on all 10 pairs
  - Tier 2.5 ('p1_gram'): zero-Barta Young + P1 PSD Gram on subsets (exact cube_bracket)
  - Tier 3 ('p12'): constant-c_lo Barta (c_m = theta/2*(1 + beta/hi_m^2) <= c_m(r_m), valid even at lo_m=0!)
                    + P1+P2 PSD matrices (A = U^T U, B = V^T V)
                    + exact AM-GM/convexity reduction to degree-7 integer Bernstein positivity on each pair
"""
import argparse
from bisect import bisect_right
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction as Q
from itertools import combinations
import json
import math
from math import comb, isqrt
import os
from pathlib import Path
import sys
import time

sys.path.insert(0, str(Path(__file__).parent))
import li5_p2_radial as rad

Z = rad.Z
N = rad.N
BETA = rad.BETA
THETA = rad.THETA
B_MOM = rad.B
D_MOM = rad.D
RATE = rad.RATE
KN = rad.KN
FIELD = rad.FIELD
TARGET = rad.GEOMETRY_TARGET
MAX_R = rad.MAX_R
OUTER_C = rad.OUTER_C
PAIRS = tuple(combinations(range(N), 2))
GRAM_PREC = 10**6


# ==================== 100% EXACT RATIONAL VERIFIER (ZERO FLOAT) ====================

def screen_q(r):
    k = bisect_right(KN, r) - 1
    if k >= len(KN) - 1:
        return FIELD[-1]
    return FIELD[k] + (FIELD[k + 1] - FIELD[k]) * (r - KN[k]) / (KN[k + 1] - KN[k])


def min_1d_q(i, lo, hi, line_coef, quad_coef=Q(0)):
    if quad_coef > 0:
        raise ValueError("positive radial quadratic coefficient")
    pts = [lo]
    for k in KN:
        if lo < k < hi:
            pts.append(k)
    if i < len(B_MOM) and lo < B_MOM[i] < hi:
        pts.append(B_MOM[i])
    pts.append(hi)
    pts = sorted(set(pts))

    best = None
    def upd(val):
        nonlocal best
        if best is None or val < best:
            best = val

    if i >= len(B_MOM):
        for r in pts:
            upd(line_coef * r + quad_coef * r * r - screen_q(r))
        return best

    bm, dm, lam = B_MOM[i], D_MOM[i], RATE[i]
    jump = lam / (2 * dm)
    for r in pts:
        base = line_coef * r + quad_coef * r * r - screen_q(r)
        if r < bm:
            upd(base)
        else:
            upd(base + lam * (r - bm) ** 2 - jump)
    a2 = lam + quad_coef
    if a2 > 0:
        for p, q in zip(pts, pts[1:]):
            if p >= bm and q > p:
                sg = (screen_q(q) - screen_q(p)) / (q - p)
                r_star = (2 * lam * bm - (line_coef - sg)) / (2 * a2)
                if p < r_star < q:
                    upd(line_coef * r_star + quad_coef * r_star * r_star - screen_q(r_star)
                        + lam * (r_star - bm) ** 2 - jump)
    return best


def tangent_sum_q(a, b, beta):
    s = a + b
    num = a * a + b * b + beta
    y = num / s
    denom = num / (s * s)
    return y, 2 * a / s - denom, 2 * b / s - denom


def cube_bracket_q(q, grid=GRAM_PREC):
    if q <= 0:
        raise ValueError("expected a positive radicand")
    target = q.numerator * (grid ** 3) // q.denominator
    high = 1 << ((target.bit_length() + 2) // 3)
    low = 0
    while high - low > 1:
        mid = (high + low) // 2
        if mid ** 3 <= target:
            low = mid
        else:
            high = mid
    if high ** 3 <= target:
        low = high
    if not (low ** 3 <= target < (low + 1) ** 3):
        raise ValueError("invalid cube-root bracket")
    return Q(low, grid), Q(low + 1, grid)


def gram_matrix_q(factors):
    den = GRAM_PREC * GRAM_PREC
    return tuple(tuple(sum(Q(v[i] * v[j], den) for v in factors)
                       for j in range(N)) for i in range(N))


def bound_zero_barta_q(box, K=None, subset=(), outer=False):
    lo, hi = zip(*box)
    mid = tuple((a + b) / 2 for a, b in box)
    const = Q(0)
    line = [Q(-Z)] * N
    quad = [Q(0)] * N
    if outer:
        for i in (2, 3, 4):
            line[i] += OUTER_C
    subset_set = set(subset)
    for i, j in PAIRS:
        a, b = mid[i], mid[j]
        if i in subset_set and j in subset_set:
            coef = cube_bracket_q(K[i][j])[0]
            p, q = cube_bracket_q(BETA + a * a + b * b)
            scale = 2 * coef / q
            dx, dy = scale * a, scale * b
            const += Q(3, 2) * coef * p * p - dx * a - dy * b
            const -= 2 * coef * (1 / p - 1 / q) * (a * (a - lo[i]) + b * (b - lo[j]))
        else:
            total = hi[i] + hi[j]
            if total == 0:
                continue
            if outer and i >= 2:
                y = 2 * BETA / total - BETA * (a + b) / (total * total)
                dx = dy = -BETA / (total * total)
            else:
                y, dx, dy = tangent_sum_q(a, b, Q(0))
                y += 2 * BETA / total - BETA * (a + b) / (total * total)
                dx -= BETA / (total * total)
                dy -= BETA / (total * total)
            const += y - dx * a - dy * b
        line[i] += dx
        line[j] += dy
    for i in subset_set:
        quad[i] = -sum(K[i][j] for j in subset_set) / 2
    return const + sum(min_1d_q(i, lo[i], hi[i], line[i], quad[i]) for i in range(N))


def poly_add(*terms):
    L = max(len(p) for p in terms)
    out = [Q(0)] * L
    for p in terms:
        for idx, c in enumerate(p):
            out[idx] += c
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_mul(p, q):
    out = [Q(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                if b:
                    out[i + j] += a * b
    return out


def poly_scale(p, k):
    return [c * k for c in p]


def bernstein_nonneg(poly, lo, hi, max_depth=8):
    deg = len(poly) - 1
    width = hi - lo
    if width == 0:
        val = Q(0)
        for c in reversed(poly):
            val = val * lo + c
        return val >= 0
    powers = [width ** k * sum(poly[j] * comb(j, k) * lo ** (j - k) for j in range(k, deg + 1))
              for k in range(deg + 1)]
    coeffs = [sum(powers[j] * Q(comb(i, j), comb(deg, j)) for j in range(i + 1))
              for i in range(deg + 1)]
    denom = math.lcm(*(c.denominator for c in coeffs))
    irow = [int(c * denom) for c in coeffs]

    def rec(row, depth):
        if min(row) >= 0:
            return True
        if row[0] < 0 or row[-1] < 0 or depth == 0:
            return False
        d = len(row) - 1
        cur = row
        left = [cur[0] << d]
        right = [cur[-1] << d]
        for s in range(1, d + 1):
            cur = [cur[k] + cur[k + 1] for k in range(len(cur) - 1)]
            shift = d - s
            left.append(cur[0] << shift)
            right.append(cur[-1] << shift)
        return rec(left, depth - 1) and rec(right[::-1], depth - 1)

    return rec(irow, max_depth)


def sqrt_lo_q(q, denom=10**6):
    if q <= 0:
        raise ValueError("expected a positive radicand")
    k = isqrt(q.numerator * denom * denom // q.denominator)
    r = Q(k, denom)
    if r * r > q:
        raise ValueError("invalid lower square-root bound")
    return r


def sqrt_hi_q(q, denom=10**6):
    if q < 0:
        raise ValueError("negative square-root argument")
    if q == 0:
        return Q(0)
    k = isqrt(q.numerator * denom * denom // q.denominator)
    if k * k * q.denominator < q.numerator * denom * denom:
        k += 1
    r = Q(k, denom)
    if r * r < q:
        raise ValueError("invalid upper square-root bound")
    return r


def quad_min_on_interval(a, b, c, lo, hi):
    vals = [a * lo * lo + b * lo + c, a * hi * hi + b * hi + c]
    if a > 0:
        t0 = -b / (2 * a)
        if lo < t0 < hi:
            vals.append(a * t0 * t0 + b * t0 + c)
    return min(vals)


def verify_p12_constc_q(box, cert):
    """100% exact rational verifier for Tier-3 with constant c_m = THETA/2*(1 + BETA/hi_m^2) <= c_m(r_m).
    Because -Delta_{S^2, u_m} >= 0 and c_m <= c_m(r_m) for all r_m in [lo_m, hi_m],
    replacing c_m(r_m) by constant c_m is 100% rigorous (even when lo_m == 0!) and eliminates all gamma intervals!
    """
    lo, hi = zip(*box)
    mid = tuple((a + b) / 2 for a, b in box)
    rad_half = tuple((b - a) / 2 for a, b in box)

    K_vec = cert["K"]
    s_vec = cert["s"]
    U_rows = cert["U"]
    V_rows = cert["V"]
    d_slopes = cert["d_slopes"]
    m_vals = cert["m_vals"]
    t_cuts = cert["t_cuts"]
    if len(t_cuts) != len(PAIRS):
        raise ValueError("expected one angular cutoff per pair")

    K = [[Q(0)] * N for _ in range(N)]
    for idx, (i, j) in enumerate(PAIRS):
        K[i][j] = K[j][i] = K_vec[idx]

    A_mat = [[sum(row[i] * row[j] for row in U_rows) for j in range(N)] for i in range(N)]
    B_mat = [[sum(row[i] * row[j] for row in V_rows) for j in range(N)] for i in range(N)]

    c_lo = []
    for m in range(N):
        if lo[m] < 0 or lo[m] > hi[m] or hi[m] <= 0:
            raise ValueError("invalid radial interval")
        c_lo.append(THETA * (1 + BETA / (hi[m] * hi[m])) / 2)

    const = (-sum(c_lo[m] * (sum(K[m][j] ** 2 for j in range(N)) + s_vec[m] ** 2) for m in range(N))
             - sum(A_mat[i][i] + B_mat[i][i] for i in range(N)))
    line = [Q(-Z)] * N

    for idx, (i, j) in enumerate(PAIRS):
        gam = (-2 * (c_lo[i] * (1 - s_vec[i]) + c_lo[j] * (1 - s_vec[j])) * K[i][j]
               - 2 * sum(c_lo[m] * K[m][i] * K[m][j] for m in range(N) if m != i and m != j))
        Aij, Bij = A_mat[i][j], B_mat[i][j]
        ri, rj = mid[i], mid[j]
        wi, wj = rad_half[i], rad_half[j]

        if gam == 0 and Aij == 0 and Bij == 0 and t_cuts[idx] is None:
            total = hi[i] + hi[j]
            y, dx, dy = tangent_sum_q(ri, rj, Q(0))
            y += 2 * BETA / total - BETA * (ri + rj) / (total * total)
            dx -= BETA / (total * total)
            dy -= BETA / (total * total)
            const += y - dx * ri - dy * rj
            line[i] += dx
            line[j] += dy
            continue

        di, dj = d_slopes[idx]
        m_ij = m_vals[idx]
        t_cut = t_cuts[idx]
        if t_cut is None or not Q(-1) <= t_cut <= Q(1):
            raise ValueError(f"angular cutoff for pair {(i, j)} outside [-1, 1]: {t_cut}")
        A0 = ri * ri + rj * rj + BETA

        d_sq_min = ri * ri + rj * rj - 2 * ri * rj * t_cut
        if d_sq_min <= 0:
            raise ValueError("nonpositive squared pair distance")
        d_min = sqrt_lo_q(d_sq_min)
        d_max = ri + rj
        if not (d_min > 0 and d_min <= d_max):
            raise ValueError("invalid far distance interval")

        inv2rr = Q(1) / (2 * ri * rj)
        t_poly = [(ri * ri + rj * rj) * inv2rr, Q(0), -inv2rr]
        t2_poly = poly_add(poly_scale(poly_mul(t_poly, t_poly), Q(3)), [Q(-1)])
        ang_t = poly_add(
            poly_scale(t_poly, gam - 2 * Aij),
            poly_scale(t2_poly, -Bij),
            [-m_ij],
        )

        corners = [(u, v) for u in ({-wi, wi}) for v in ({-wj, wj})]
        for u, v in corners:
            uv_rr = u * v / (ri * rj)
            c0_f = (-A0 / ri * (ri * ri - rj * rj) * u
                    - A0 / rj * (rj * rj - ri * ri) * v
                    - A0 * (u * u + v * v - uv_rr * (ri * ri + rj * rj)))
            c2_f = 2 * A0 + (4 * ri - A0 / ri) * u + (4 * rj - A0 / rj) * v - A0 * uv_rr
            lin_shift = -di * (ri + u) - dj * (rj + v)
            poly_deg4 = poly_add(ang_t, [lin_shift])
            poly_full = poly_add([c0_f, Q(0), c2_f], [Q(0), Q(0), Q(0)] + poly_scale(poly_deg4, Q(2)))
            if not bernstein_nonneg(poly_full, d_min, d_max, max_depth=8):
                raise ValueError(f"Bernstein fail {(i,j)}")

        if t_cut < 1:
            gap_max = max(abs(hi[i] - lo[j]), abs(hi[j] - lo[i]))
            D_max_sq = gap_max * gap_max + 2 * hi[i] * hi[j] * (1 - t_cut)
            D_max = sqrt_hi_q(D_max_sq)
            f_min_close = (lo[i] * lo[i] + lo[j] * lo[j] + BETA) / D_max
            lin_pen = max(di * lo[i], di * hi[i]) + max(dj * lo[j], dj * hi[j])
            qmin = quad_min_on_interval(-3 * Bij, gam - 2 * Aij, Bij, t_cut, Q(1))
            if f_min_close + qmin - lin_pen < m_ij:
                raise ValueError(f"Close fail {(i,j)}")

        const += m_ij
        line[i] += di
        line[j] += dj

    return const + sum(min_1d_q(i, lo[i], hi[i], line[i]) for i in range(N))


def normalize_box(box):
    lo, hi = map(list, zip(*box))
    for i in range(1, N):
        lo[i] = max(lo[i], lo[i - 1])
    for i in range(N - 2, -1, -1):
        hi[i] = min(hi[i], hi[i + 1])
    return tuple(zip(lo, hi))


def split_box(box, axis, cut=None):
    low, high = box[axis]
    mid = (low + high) / 2 if cut is None else cut
    if not (low < mid < high):
        raise ValueError("split must lie strictly inside the axis interval")
    return [normalize_box(box[:axis] + (sub,) + box[axis + 1:]) for sub in ((low, mid), (mid, high))]


# ==================== FAST NUMERICAL PROPOSALS (SEARCH ONLY) ====================

def propose_p1_gram(box, subset, np_mod, min_fn):
    np = np_mod
    center = np.array([float((a + b) / 2) for a, b in box])[list(subset)]
    ij = np.triu_indices(len(subset), 1)
    a, b = center[ij[0]], center[ij[1]]
    w = (float(BETA) + a * a + b * b) ** (2.0 / 3.0)
    kinetic = center ** 2

    def fun(x):
        v = np.exp(x)
        third = v ** 3
        cross = w * v[ij[0]] * v[ij[1]]
        s_th = float(np.sum(third))
        k_th = float(kinetic @ third)
        remainder = -0.5 * k_th * s_th
        grad = -1.5 * third * (kinetic * s_th + k_th)
        np.add.at(grad, ij[0], 1.5 * cross)
        np.add.at(grad, ij[1], 1.5 * cross)
        return -(1.5 * float(np.sum(cross)) + remainder), -grad

    shell = max(0.05, float(np.median(center)))
    scale = ((float(BETA) + 2.0 * shell ** 2) / (math.sqrt(8.0 / 3.0) * shell) ** 3) ** (1.0 / 6.0)
    initial = np.full(len(subset), math.log(max(1e-3, scale)))
    opt = min_fn(fun, initial, jac=True, method="L-BFGS-B",
                 bounds=[(-10.0, 8.0)] * len(subset),
                 options={"maxiter": 25, "ftol": 1e-8, "gtol": 1e-6})
    vec = [0] * N
    for i, val in zip(subset, np.exp(3.0 * opt.x)):
        vec[i] = max(1, round(float(val) * GRAM_PREC))
    return [vec]


def propose_dual_constc(box, np_mod, min_fn, x_init=None):
    """Optimize (U, V, s, K) directly for fixed c = c_lo = theta/2*(1 + beta/hi^2) at box midpoint!"""
    np = np_mod
    hi_f = np.array([float(b) for _, b in box])
    mid_f = np.array([float((a + b) / 2) for a, b in box])
    beta_f, theta_f = float(BETA), float(THETA)
    II, JJ = np.triu_indices(N, 1)
    a, b = mid_f[II], mid_f[JJ]
    A_r = a * a + b * b
    numer = A_r + beta_f
    p2_r = 2.0 * a * b
    t_grid = -np.cos(np.linspace(0, math.pi, 45))
    t2_grid = 3.0 * t_grid * t_grid - 1.0
    d_grid = np.sqrt(np.maximum(1e-24, A_r[:, None] - p2_r[:, None] * t_grid[None, :]))
    f_grid = numer[:, None] / d_grid
    scale_e = max(1.0, float(np.median(numer / np.sqrt(A_r))))

    c = 0.5 * theta_f * (1.0 + beta_f / (hi_f * hi_f))
    sc_s = np.sqrt(c)
    sc_k = np.sqrt(c[II] + c[JJ])
    H = 1.0 + 1.0 / (a * a) + 1.0 / (b * b)
    rate = (A_r + beta_f) * a * b / (2.0 * theta_f * (A_r ** 1.5) * H)
    kt0 = np.clip(np.minimum(rate, 4.0) * sc_k, 0.0, 2.5)

    rank = 5
    nr = rank * N

    def obj(x, tau):
        U = x[:nr].reshape(rank, N)
        V = x[nr:2 * nr].reshape(rank, N)
        st = x[2 * nr:2 * nr + N]
        kt = x[2 * nr + N:2 * nr + N + 10]
        s_vec = st / sc_s
        k_vec = kt / sc_k
        K = np.zeros((N, N)); K[II, JJ] = K[JJ, II] = k_vec
        A_mat = U.T @ U; B_mat = V.T @ V
        KcK = K.T @ (c[:, None] * K)
        cs = c * (1.0 - s_vec)
        gamma = -2.0 * (cs[II] + cs[JJ]) * k_vec - 2.0 * KcK[II, JJ]
        const = -float(np.sum(kt * kt)) - float(np.sum(st * st)) - np.trace(A_mat) - np.trace(B_mat)
        lin = gamma - 2.0 * A_mat[II, JJ]
        phi = f_grid + lin[:, None] * t_grid[None, :] - B_mat[II, JJ][:, None] * t2_grid[None, :]
        m = np.min(phi, axis=1, keepdims=True)
        ex = np.exp(-tau * (phi - m))
        Z_ex = np.sum(ex, axis=1, keepdims=True)
        val = const + float(np.sum(m[:, 0] - np.log(Z_ex[:, 0]) / tau))
        p = ex / Z_ex
        et = p @ t_grid; et2 = p @ t2_grid
        G_A = -np.eye(N); G_A[II, JJ] = G_A[JJ, II] = -et
        G_B = -np.eye(N); G_B[II, JJ] = G_B[JJ, II] = -0.5 * et2
        grad_s = -2.0 * c * s_vec
        np.add.at(grad_s, II, 2.0 * c[II] * k_vec * et)
        np.add.at(grad_s, JJ, 2.0 * c[JJ] * k_vec * et)
        E_mat = np.zeros((N, N)); E_mat[II, JJ] = E_mat[JJ, II] = et
        CK = c[:, None] * K
        grad_K_mat = -2.0 * (CK @ E_mat + E_mat @ CK)
        grad_k = -2.0 * (c[II] + c[JJ]) * k_vec - 2.0 * (cs[II] + cs[JJ]) * et + grad_K_mat[II, JJ]
        return -val, -np.concatenate([(2.0 * U @ G_A).ravel(), (2.0 * V @ G_B).ravel(),
                                      grad_s / sc_s, grad_k / sc_k])

    if x_init is None:
        x = np.concatenate([(0.3 * np.eye(rank, N)).ravel(), (0.3 * np.eye(rank, N)).ravel(), np.zeros(N), kt0])
        taus = (12.0 / scale_e, 140.0 / scale_e)
        maxit = 60
    else:
        x = x_init.copy()
        taus = (140.0 / scale_e,)
        maxit = 35
    for tau in taus:
        sol = min_fn(obj, x, args=(tau,), jac=True, method="L-BFGS-B",
                     options={"maxiter": maxit, "ftol": 1e-10, "gtol": 1e-6})
        x = sol.x

    U_raw = x[:nr].reshape(rank, N)
    V_raw = x[nr:2 * nr].reshape(rank, N)
    s_raw = x[2 * nr:2 * nr + N] / sc_s
    k_raw = x[2 * nr + N:2 * nr + N + 10] / sc_k

    def compress(M_raw, tol=5e-4):
        vals, vecs = np.linalg.eigh(M_raw.T @ M_raw)
        return [np.sqrt(val) * vec for val, vec in zip(vals, vecs.T) if val > tol]

    def rq(val, den=2000):
        return Q(round(float(val) * den), den)

    K_q = []
    for idx, (i, j) in enumerate(PAIRS):
        den_k = min(2000000, 2000 * max(1, int(math.ceil(float(c[i] + c[j])))))
        K_q.append(rq(k_raw[idx], den_k))
    s_q = []
    for i in range(N):
        den_s = min(2000000, 2000 * max(1, int(math.ceil(float(c[i])))))
        s_q.append(rq(s_raw[i], den_s))

    return (K_q, s_q,
            [tuple(rq(v) for v in row) for row in compress(U_raw)],
            [tuple(rq(v) for v in row) for row in compress(V_raw)]), x


def _float_min_1d(i, lo, hi, line_coef, KN_f, FIELD_f, B_f, D_f, RATE_f):
    pts = [lo]
    for k in KN_f:
        if lo < k < hi:
            pts.append(k)
    if i < len(B_f) and lo < B_f[i] < hi:
        pts.append(B_f[i])
    pts.append(hi)
    pts = sorted(set(pts))

    def scr(r):
        k = bisect_right(KN_f, r) - 1
        if k >= len(KN_f) - 1:
            return FIELD_f[-1]
        return FIELD_f[k] + (FIELD_f[k + 1] - FIELD_f[k]) * (r - KN_f[k]) / (KN_f[k + 1] - KN_f[k])

    if i >= len(B_f):
        return min(line_coef * r - scr(r) for r in pts)
    bm, dm, lam = B_f[i], D_f[i], RATE_f[i]
    jump = lam / (2.0 * dm)
    best = 1e30
    for r in pts:
        v = line_coef * r - scr(r)
        if r >= bm:
            v += lam * (r - bm) ** 2 - jump
        if v < best:
            best = v
    for p, q in zip(pts, pts[1:]):
        if p >= bm and q > p:
            sg = (scr(q) - scr(p)) / (q - p)
            rs = bm - (line_coef - sg) / (2.0 * lam)
            if p < rs < q:
                v = line_coef * rs - scr(rs) + lam * (rs - bm) ** 2 - jump
                if v < best:
                    best = v
    return best


def eval_constc_cert(box, K_q, s_q, U_q, V_q, np_mod):
    np = np_mod
    lo_f = np.array([float(a) for a, _ in box])
    hi_f = np.array([float(b) for _, b in box])
    mid_f = 0.5 * (lo_f + hi_f)
    w_f = 0.5 * (hi_f - lo_f)
    beta_f, theta_f = float(BETA), float(THETA)
    KN_f = [float(x) for x in KN]
    FIELD_f = [float(x) for x in FIELD]
    B_f = [float(x) for x in B_MOM]
    D_f = [float(x) for x in D_MOM]
    RATE_f = [float(x) for x in RATE]

    K_f = np.zeros((N, N))
    for idx, (i, j) in enumerate(PAIRS):
        K_f[i, j] = K_f[j, i] = float(K_q[idx])
    s_f = np.array([float(v) for v in s_q])
    A_f = sum(np.outer([float(v) for v in r], [float(v) for v in r]) for r in U_q) if U_q else np.zeros((N, N))
    B_f_mat = sum(np.outer([float(v) for v in r], [float(v) for v in r]) for r in V_q) if V_q else np.zeros((N, N))
    c_lo = 0.5 * theta_f * (1.0 + beta_f / (hi_f * hi_f))

    const_f = (-float(np.sum(c_lo[:, None] * (K_f * K_f))) - float(c_lo @ (s_f * s_f))
               - float(np.trace(A_f) + np.trace(B_f_mat)))
    line_f = np.full(N, -float(Z))

    ts_grid = np.linspace(-1.0, 1.0, 101)
    d_slopes_q = []
    t_cuts_q = []
    m_vals_q = []
    axis_loss = np.zeros(N)

    for idx, (i, j) in enumerate(PAIRS):
        gam = -2.0 * (c_lo[i] * (1.0 - s_f[i]) + c_lo[j] * (1.0 - s_f[j])) * K_f[i, j]
        for m in range(N):
            if m != i and m != j:
                gam -= 2.0 * c_lo[m] * K_f[m, i] * K_f[m, j]
        Aij, Bij = A_f[i, j], B_f_mat[i, j]
        ri, rj = mid_f[i], mid_f[j]
        wi, wj = w_f[i], w_f[j]

        if gam == 0 and Aij == 0 and Bij == 0:
            s = ri + rj
            total = hi_f[i] + hi_f[j]
            num = ri * ri + rj * rj
            y = num / s + 2.0 * beta_f / total - beta_f * s / (total * total)
            den = num / (s * s)
            dx = 2.0 * ri / s - den - beta_f / (total * total)
            dy = 2.0 * rj / s - den - beta_f / (total * total)
            const_f += y - dx * ri - dy * rj
            line_f[i] += dx
            line_f[j] += dy
            d_slopes_q.append((Q(0), Q(0)))
            t_cuts_q.append(None)
            m_vals_q.append(None)
            continue

        A0 = ri * ri + rj * rj + beta_f
        ds = np.sqrt(np.maximum(1e-24, ri * ri + rj * rj - 2.0 * ri * rj * ts_grid))
        phi = A0 / ds + (gam - 2.0 * Aij) * ts_grid - Bij * (3.0 * ts_grid * ts_grid - 1.0)
        pmin = float(np.min(phi))
        mask = phi <= pmin + 0.05
        t_lo_m, t_hi_m = float(ts_grid[mask][0]), float(ts_grid[mask][-1])

        def drv(tv):
            d0 = math.sqrt(max(1e-24, ri * ri + rj * rj - 2.0 * ri * rj * tv))
            return (2.0 * ri / d0 - A0 * (ri - rj * tv) / (d0 ** 3),
                    2.0 * rj / d0 - A0 * (rj - ri * tv) / (d0 ** 3))
        gi1, gj1 = drv(t_lo_m)
        gi2, gj2 = drv(t_hi_m)
        di_q = Q(round(0.5 * (gi1 + gi2) * 4000), 4000)
        dj_q = Q(round(0.5 * (gj1 + gj2) * 4000), 4000)
        d_slopes_q.append((di_q, dj_q))
        di_f, dj_f = float(di_q), float(dj_q)

        gap_max = max(abs(hi_f[i] - lo_f[j]), abs(hi_f[j] - lo_f[i]))
        lin_pen = max(di_f * lo_f[i], di_f * hi_f[i]) + max(dj_f * lo_f[j], dj_f * hi_f[j])
        corners_f = [(-wi, -wj), (-wi, wj), (wi, -wj), (wi, wj)]
        cands = [Q(1)] if abs(ri - rj) > 1e-5 * (ri + rj) else []
        cands.extend([Q(k, 20) for k in (18, 15, 11, 6, 0)])

        best_m = -1e30
        best_tc = Q(1)
        pt_m = pmin - di_f * ri - dj_f * rj

        for tc in cands:
            tcf = float(tc)
            d_sq_min = ri * ri + rj * rj - 2.0 * ri * rj * tcf
            if d_sq_min <= 1e-12:
                continue
            d_lo = math.sqrt(d_sq_min)
            d_hi = ri + rj
            # Chebyshev-clustered grid (dense near d_lo where 1/d^3 is steep!)
            u_cheb = 0.5 * (1.0 - np.cos(np.linspace(0.0, math.pi, 81)))
            d_pts = d_lo + (d_hi - d_lo) * (u_cheb ** 1.5)
            t_pts = (ri * ri + rj * rj - d_pts * d_pts) / (2.0 * ri * rj)
            t2_pts = 3.0 * t_pts * t_pts - 1.0
            gi_pts = 2.0 * ri / d_pts - A0 * (ri * ri - rj * rj + d_pts * d_pts) / (2.0 * ri * d_pts ** 3)
            gj_pts = 2.0 * rj / d_pts - A0 * (rj * rj - ri * ri + d_pts * d_pts) / (2.0 * rj * d_pts ** 3)
            base_p = A0 / d_pts + (gam - 2.0 * Aij) * t_pts - Bij * t2_pts - di_f * ri - dj_f * rj
            m_reg1 = min(
                float(np.min(base_p + (gi_pts - di_f) * u + (gj_pts - dj_f) * v
                             - A0 * (u * u + v * v - 2.0 * u * v * t_pts) / (2.0 * d_pts ** 3)))
                for u, v in corners_f
            )
            m_tot = m_reg1
            if tc < 1:
                D_max = math.sqrt(gap_max * gap_max + 2.0 * hi_f[i] * hi_f[j] * (1.0 - tcf))
                f_close = (lo_f[i] ** 2 + lo_f[j] ** 2 + beta_f) / D_max
                a2, b2, c2 = -3.0 * Bij, gam - 2.0 * Aij, Bij
                qv = min(a2 * tcf * tcf + b2 * tcf + c2, a2 + b2 + c2)
                if a2 > 0:
                    t0 = -b2 / (2.0 * a2)
                    if tcf < t0 < 1.0:
                        qv = min(qv, a2 * t0 * t0 + b2 * t0 + c2)
                m_tot = min(m_tot, f_close + qv - lin_pen)
            if m_tot > best_m:
                best_m = m_tot
                best_tc = tc

        pair_loss = max(0.0, pt_m - best_m)
        axis_loss[i] += pair_loss * (wi / (wi + wj + 1e-12))
        axis_loss[j] += pair_loss * (wj / (wi + wj + 1e-12))
        t_cuts_q.append(best_tc)
        m_q = Q(math.floor((best_m - 2e-4) * 4000), 4000)
        m_vals_q.append(m_q)
        const_f += float(m_q)
        line_f[i] += di_f
        line_f[j] += dj_f

    tot_f = const_f + sum(_float_min_1d(i, lo_f[i], hi_f[i], line_f[i], KN_f, FIELD_f, B_f, D_f, RATE_f) for i in range(N))
    cert = dict(K=K_q, s=s_q, U=U_q, V=V_q, d_slopes=d_slopes_q, m_vals=m_vals_q, t_cuts=t_cuts_q)
    return tot_f, cert, axis_loss


def encode_cert(cert):
    return dict(
        K=[str(x) for x in cert["K"]],
        s=[str(x) for x in cert["s"]],
        U=[[str(x) for x in row] for row in cert["U"]],
        V=[[str(x) for x in row] for row in cert["V"]],
        d_slopes=[[str(a), str(b)] for a, b in cert["d_slopes"]],
        m_vals=[None if x is None else str(x) for x in cert["m_vals"]],
        t_cuts=[None if x is None else str(x) for x in cert["t_cuts"]],
    )


def decode_cert(raw):
    return dict(
        K=[Q(x) for x in raw["K"]],
        s=[Q(x) for x in raw["s"]],
        U=[tuple(Q(x) for x in row) for row in raw["U"]],
        V=[tuple(Q(x) for x in row) for row in raw["V"]],
        d_slopes=[(Q(a), Q(b)) for a, b in raw["d_slopes"]],
        m_vals=[None if x is None else Q(x) for x in raw["m_vals"]],
        t_cuts=[None if x is None else Q(x) for x in raw["t_cuts"]],
    )


def solve_subtree(task):
    """Solve one independent subtree (box, path_prefix) in a worker process."""
    box0, prefix, max_nodes = task
    os.environ["OMP_NUM_THREADS"] = "1"
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    os.environ["MKL_NUM_THREADS"] = "1"
    import numpy as np
    from scipy.optimize import minimize

    t0 = time.monotonic()
    active = [(box0, prefix, None, None, None)]  # (box, path, parent_gram, parent_p12, parent_x)
    accepted = []
    splits = {}
    lowest = None
    processed = 0
    fail = None
    tier_counts = {"outer": 0, "triangle": 0, "p1_gram": 0, "p12": 0}
    target_f = float(TARGET)

    while active and processed < max_nodes:
        box, path, parent_g, parent_p12, parent_x = active.pop()
        processed += 1

        # Tier 1: outer
        low = bound_zero_barta_q(box, outer=True)
        if low >= TARGET:
            accepted.append([path, "outer", None])
            tier_counts["outer"] += 1
            lowest = low if lowest is None else min(lowest, low)
            continue

        # Tier 2: triangle
        low2 = bound_zero_barta_q(box, outer=False)
        if low2 >= TARGET:
            accepted.append([path, "triangle", None])
            tier_counts["triangle"] += 1
            lowest = low2 if lowest is None else min(lowest, low2)
            continue

        # Tier 2.5: p1_gram (zero-Barta, zero-Bernstein!)
        rel_w_big = max(float(b - a) / (1.0 + float(a)) for a, b in box)
        new_parent_g = parent_g
        certified_g = False
        if parent_g is not None:
            pg_sub, pg_fac = parent_g
            bg = bound_zero_barta_q(box, gram_matrix_q(pg_fac), pg_sub)
            if bg >= TARGET:
                accepted.append([path, "p1_gram", [list(pg_sub), pg_fac]])
                tier_counts["p1_gram"] += 1
                lowest = bg if lowest is None else min(lowest, bg)
                certified_g = True
        if not certified_g and rel_w_big < 1.1:
            mid = [(a + b) / 2 for a, b in box]
            opts = [
                tuple(i for i, r in enumerate(mid) if 3 * r >= mid[-1]),
                tuple(range(N)),
                (1, 2, 3, 4),
                (2, 3, 4),
            ]
            subsets = list(dict.fromkeys(s for s in opts if len(s) >= 2))
            best_g = max(low, low2)
            for sub in subsets:
                fac = propose_p1_gram(box, sub, np, minimize)
                bg = bound_zero_barta_q(box, gram_matrix_q(fac), sub)
                if bg > best_g:
                    best_g = bg
                    new_parent_g = (sub, fac)
                if bg >= TARGET:
                    accepted.append([path, "p1_gram", [list(sub), fac]])
                    tier_counts["p1_gram"] += 1
                    lowest = bg if lowest is None else min(lowest, bg)
                    certified_g = True
                    break
        if certified_g:
            continue

        # Tier 3: constant-c_lo Barta + P1+P2 PSD + integer Bernstein (valid even at lo=0!)
        rel_w = max(float(b - a) / (0.25 + float(a)) for a, b in box)
        axis_loss = None
        new_parent_p12 = parent_p12
        new_parent_x = parent_x
        certified_t3 = False

        if rel_w < 0.75:
            def try_certify(f_val, cert):
                nonlocal lowest
                if f_val < target_f + 2e-4:
                    return False
                buf_f = min(0.02, max(0.0, (f_val - target_f) / 25.0))
                buf_q = Q(math.floor(buf_f * 2000), 2000)
                cur = dict(cert)
                if buf_q > 0:
                    cur["m_vals"] = [None if m is None else m - buf_q for m in cert["m_vals"]]
                else:
                    cur["m_vals"] = list(cert["m_vals"])
                # Up to 6 targeted per-pair refinements if Bernstein misses by a hair on a steep pair
                for _ in range(6):
                    try:
                        q_val = verify_p12_constc_q(box, cur)
                        if q_val >= TARGET:
                            accepted.append([path, "p12", encode_cert(cur)])
                            tier_counts["p12"] += 1
                            lowest = q_val if lowest is None else min(lowest, q_val)
                            return True
                        return False
                    except ValueError as exc:
                        msg = str(exc)
                        if "Bernstein fail (" in msg or "Close fail (" in msg:
                            # Extract failing pair (i, j) and nudge ONLY that pair down by 1/250
                            pair_str = msg.split("(", 1)[1].split(")", 1)[0]
                            pi, pj = map(int, pair_str.split(","))
                            pidx = PAIRS.index((pi, pj))
                            cur["m_vals"] = list(cur["m_vals"])
                            cur["m_vals"][pidx] = cur["m_vals"][pidx] - Q(1, 250)
                        else:
                            return False
                return False

            if parent_p12 is not None:
                f_val, cert, aloss = eval_constc_cert(box, *parent_p12, np)
                axis_loss = aloss
                if try_certify(f_val, cert):
                    certified_t3 = True

            if not certified_t3 and rel_w < 0.45:
                if parent_x is not None:
                    dual, x_opt = propose_dual_constc(box, np, minimize, x_init=parent_x)
                    f_val, cert, aloss = eval_constc_cert(box, *dual, np)
                    axis_loss = aloss
                    if try_certify(f_val, cert):
                        new_parent_p12, new_parent_x = dual, x_opt
                        certified_t3 = True
                if not certified_t3:
                    dual, x_opt = propose_dual_constc(box, np, minimize, x_init=None)
                    new_parent_p12, new_parent_x = dual, x_opt
                    f_val, cert, aloss = eval_constc_cert(box, *dual, np)
                    axis_loss = aloss
                    if try_certify(f_val, cert):
                        certified_t3 = True

        if certified_t3:
            continue

        if len(path) >= 90:
            fail = {"box": [[str(a), str(b)] for a, b in box], "path": path,
                    "rel_w": rel_w, "outer": float(low), "tri": float(low2)}
            break

        cut = None
        axis = None
        for m in (0, 1):
            if box[m][0] < B_MOM[m] < box[m][1] and float(box[m][1] - box[m][0]) < 1.5:
                axis = m
                cut = B_MOM[m]
                break
        if axis is None:
            if axis_loss is not None and float(np.max(axis_loss)) > 1e-3:
                scores = [float(axis_loss[i]) + 0.15 * float(box[i][1] - box[i][0]) / (0.25 + float(box[i][0]))
                          for i in range(N)]
                axis = max(range(N), key=lambda i: scores[i])
            else:
                axis = max(range(N), key=lambda i: float(box[i][1] - box[i][0]) / (0.4 + float(box[i][0])))

        splits[path] = [axis, None if cut is None else str(cut)]
        children = split_box(box, axis, cut)
        active.extend((ch, path + str(j), new_parent_g, new_parent_p12, new_parent_x)
                      for j, ch in reversed(list(enumerate(children))))

    return dict(
        prefix=prefix,
        done=(not active and fail is None),
        processed=processed,
        leaves=len(accepted),
        tier_counts=tier_counts,
        lowest=str(lowest) if lowest is not None else None,
        unvisited=len(active),
        fail=fail,
        seconds=time.monotonic() - t0,
        splits=splits,
        records=accepted,
    )


def search_parallel(output, max_nodes_per_task, workers=6, frontier_size=120):
    """Smart BFS split root to frontier_size CORE boxes (pruning outer, triangle, AND p1_gram during BFS!),
    then certify all remaining core subtrees in parallel across <= 6 CPU cores!
    """
    import numpy as np
    from scipy.optimize import minimize

    t0 = time.monotonic()
    if rad.tail_bound(MAX_R) < TARGET:
        raise ValueError("tail bound below target")
    root = ((Q(0), MAX_R),) * N
    queue = [(root, "")]
    accepted = []
    splits = {}
    tier_counts = {"outer": 0, "triangle": 0, "p1_gram": 0, "p12": 0}
    lowest = None

    while queue and len(queue) < frontier_size:
        box, path = queue.pop(0)
        low = bound_zero_barta_q(box, outer=True)
        if low >= TARGET:
            accepted.append([path, "outer", None])
            tier_counts["outer"] += 1
            lowest = low if lowest is None else min(lowest, low)
            continue
        low2 = bound_zero_barta_q(box, outer=False)
        if low2 >= TARGET:
            accepted.append([path, "triangle", None])
            tier_counts["triangle"] += 1
            lowest = low2 if lowest is None else min(lowest, low2)
            continue
        rel_w_big = max(float(b - a) / (1.0 + float(a)) for a, b in box)
        cert_g = False
        if rel_w_big < 1.1:
            mid = [(a + b) / 2 for a, b in box]
            opts = [tuple(i for i, r in enumerate(mid) if 3 * r >= mid[-1]),
                    tuple(range(N)), (1, 2, 3, 4), (2, 3, 4)]
            for sub in list(dict.fromkeys(s for s in opts if len(s) >= 2)):
                fac = propose_p1_gram(box, sub, np, minimize)
                bg = bound_zero_barta_q(box, gram_matrix_q(fac), sub)
                if bg >= TARGET:
                    accepted.append([path, "p1_gram", [list(sub), fac]])
                    tier_counts["p1_gram"] += 1
                    lowest = bg if lowest is None else min(lowest, bg)
                    cert_g = True
                    break
        if cert_g:
            continue
        cut = None
        axis = None
        for m in (0, 1):
            if box[m][0] < B_MOM[m] < box[m][1] and float(box[m][1] - box[m][0]) < 1.5:
                axis = m
                cut = B_MOM[m]
                break
        if axis is None:
            axis = max(range(N), key=lambda i: float(box[i][1] - box[i][0]) / (0.4 + float(box[i][0])))
        splits[path] = [axis, None if cut is None else str(cut)]
        for j, ch in enumerate(split_box(box, axis, cut)):
            queue.append((ch, path + str(j)))

    print(f"Smart core frontier ready: {len(queue)} tasks ({len(accepted)} pruned in BFS: {tier_counts}) in {time.monotonic()-t0:.2f}s", flush=True)

    tasks = [(box, path, max_nodes_per_task) for box, path in queue]
    total_processed = len(accepted) + len(splits)
    all_done = True
    fails = []
    unvisited_total = 0

    with ProcessPoolExecutor(max_workers=workers) as ex:
        futs = {ex.submit(solve_subtree, t): t for t in tasks}
        done_cnt = 0
        for fut in as_completed(futs):
            res = fut.result()
            done_cnt += 1
            total_processed += res["processed"]
            accepted.extend(res["records"])
            splits.update(res["splits"])
            for k, v in res["tier_counts"].items():
                tier_counts[k] += v
            if res["lowest"] is not None:
                lv = Q(res["lowest"])
                lowest = lv if lowest is None else min(lowest, lv)
            if not res["done"]:
                all_done = False
                unvisited_total += res["unvisited"]
                if res["fail"] is not None:
                    fails.append(res["fail"])
            print(f"[{done_cnt:2d}/{len(tasks)}] prefix={res['prefix']:<12} done={res['done']} leaves={res['leaves']:5d} {res['tier_counts']} t={res['seconds']:.1f}s (cum_leaves={len(accepted)})", flush=True)

    info = dict(
        status="certified" if all_done else "partial",
        target=str(TARGET),
        max_r=str(MAX_R),
        tail_bound=str(rad.tail_bound(MAX_R)),
        processed=total_processed,
        leaves=len(accepted),
        tier_counts=tier_counts,
        max_depth=max((len(x[0]) for x in accepted), default=0),
        smallest_slack=float(lowest - TARGET) if lowest is not None else None,
        unvisited=unvisited_total,
        fails=fails[:5],
        seconds=time.monotonic() - t0,
        splits=splits,
        records=accepted,
    )
    Path(output).write_text(json.dumps(info, separators=(",", ":")) + "\n")
    print({k: v for k, v in info.items() if k not in ("records", "splits")}, flush=True)


def replay(output):
    """100% EXACT RATIONAL REPLAY — zero numpy, zero scipy, zero float in verification!"""
    t0 = time.monotonic()
    info = json.loads(Path(output).read_text())
    if info["status"] != "certified":
        raise ValueError(f"Not certified: {info['status']}")
    if not (Q(info["target"]) == TARGET and Q(info["max_r"]) == MAX_R):
        raise ValueError("geometry target or maximum radius differs")
    if rad.tail_bound(MAX_R) < TARGET:
        raise ValueError("tail bound below target")
    splits = info["splits"]
    records = {row[0]: row[1:] for row in info["records"]}
    if not (len(records) == len(info["records"]) == info["leaves"]):
        raise ValueError("duplicate leaf or inconsistent leaf count")

    active = [(((Q(0), MAX_R),) * N, "")]
    seen = set()
    lowest = None
    while active:
        box, path = active.pop()
        if path not in records:
            axis, cut_str = splits[path]
            if not (0 <= axis < N):
                raise ValueError("invalid split axis")
            cut = None if cut_str is None else Q(cut_str)
            for j, child in enumerate(split_box(box, axis, cut)):
                active.append((child, path + str(j)))
            continue
        if path in splits:
            raise ValueError("leaf is also a split")
        kind, payload = records[path]
        if kind == "outer":
            bound = bound_zero_barta_q(box, outer=True)
        elif kind == "triangle":
            bound = bound_zero_barta_q(box, outer=False)
        elif kind == "p1_gram":
            sub, fac = payload
            if not (sub == sorted(set(sub)) and set(sub) <= set(range(N)) and len(sub) >= 2):
                raise ValueError("invalid Gram subset")
            if not (fac and all(len(v) == N for v in fac)):
                raise ValueError("invalid Gram factors")
            K = gram_matrix_q(fac)
            if not all(K[i][j] > 0 for i, j in combinations(sub, 2)):
                raise ValueError("nonpositive Gram pair coefficient")
            bound = bound_zero_barta_q(box, K, sub)
        elif kind == "p12":
            bound = verify_p12_constc_q(box, decode_cert(payload))
        else:
            raise ValueError(kind)
        if bound < TARGET:
            raise ValueError(f"leaf {path} ({kind}) below target: {bound}")
        lowest = bound if lowest is None else min(lowest, bound)
        seen.add(path)
    if seen != set(records):
        raise ValueError("unreachable leaf records")
    print(json.dumps(dict(
        status="replayed_exact_rational",
        target=str(TARGET),
        leaves=len(seen),
        max_depth=max(map(len, seen)),
        smallest_slack=float(lowest - TARGET),
        seconds=time.monotonic() - t0,
    ), indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output")
    parser.add_argument("--max-nodes-per-task", type=int, default=4000)
    parser.add_argument("--workers", type=int, default=6)
    parser.add_argument("--frontier", type=int, default=64)
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    if args.replay:
        replay(args.output)
    else:
        search_parallel(args.output, args.max_nodes_per_task, args.workers, args.frontier)
