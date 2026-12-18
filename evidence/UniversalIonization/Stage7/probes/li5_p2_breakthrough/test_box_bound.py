"""Test tightness and speed of exact-rational Tier-3 (P1+P2+Barta+Bernstein) box bound."""
import math
import time
from bisect import bisect_right
from fractions import Fraction as Q
from itertools import combinations
from math import comb, isqrt
from pathlib import Path
import sys
import numpy as np

sys.path.insert(0, str(Path(__file__).parent))
import li5_p2_radial as rad
import scan_li5_p2 as sp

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
PAIRS = tuple(combinations(range(N), 2))


def screen_q(r):
    k = bisect_right(KN, r) - 1
    if k >= len(KN) - 1:
        return FIELD[-1]
    return FIELD[k] + (FIELD[k + 1] - FIELD[k]) * (r - KN[k]) / (KN[k + 1] - KN[k])


def min_1d_q(i, lo, hi, line_coef):
    """Exact rational min over r in [lo, hi] of line_coef*r - screen(r) + moment_i(r)."""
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
            upd(line_coef * r - screen_q(r))
        return best

    bm, dm, lam = B_MOM[i], D_MOM[i], RATE[i]
    jump = lam / (2 * dm)
    # Check point values (if r >= bm, moment is lam*(r-bm)^2 - jump; if r < bm, 0)
    for r in pts:
        base = line_coef * r - screen_q(r)
        if r < bm:
            upd(base)
        else:
            upd(base + lam * (r - bm) ** 2 - jump)
    # Check left-limit at bm if lo < bm <= hi (strictly greater than right-limit, already covered by r >= bm, wait:
    # if r approaches bm from left, value -> line_coef*bm - screen(bm) > right value, so endpoints cover it!)
    # Check interior quadratic vertices on segments [p, q] with p >= bm:
    for p, q in zip(pts, pts[1:]):
        if p >= bm and q > p:
            sg = (screen_q(q) - screen_q(p)) / (q - p)
            # f(r) = lam*(r-bm)^2 + (line_coef - sg)*r + const
            # f'(r) = 2*lam*(r-bm) + (line_coef - sg) = 0 => r* = bm - (line_coef - sg)/(2*lam)
            r_star = bm - (line_coef - sg) / (2 * lam)
            if p < r_star < q:
                upd(line_coef * r_star - screen_q(r_star) + lam * (r_star - bm) ** 2 - jump)
    return best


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
    """Exact rational Bernstein positivity certificate for poly(d) >= 0 on [lo, hi]."""
    deg = len(poly) - 1
    width = hi - lo
    if width == 0:
        val = Q(0)
        for c in reversed(poly):
            val = val * lo + c
        return val >= 0
    # Shift poly(lo + width * u) for u in [0, 1]
    powers = [width ** k * sum(poly[j] * comb(j, k) * lo ** (j - k) for j in range(k, deg + 1))
              for k in range(deg + 1)]
    coeffs = [sum(powers[j] * Q(comb(i, j), comb(deg, j)) for j in range(i + 1))
              for i in range(deg + 1)]

    def rec(row, depth):
        if min(row) >= 0:
            return True
        if row[0] < 0 or row[-1] < 0 or depth == 0:
            return False
        left, right = [row[0]], [row[-1]]
        cur = row
        while len(cur) > 1:
            cur = [(a + b) / 2 for a, b in zip(cur, cur[1:])]
            left.append(cur[0])
            right.append(cur[-1])
        return rec(left, depth - 1) and rec(right[::-1], depth - 1)

    return rec(coeffs, max_depth)


def sqrt_lo_q(q, denom=10**6):
    assert q > 0
    k = isqrt(q.numerator * denom * denom // q.denominator)
    r = Q(k, denom)
    assert r * r <= q
    return r


def sqrt_hi_q(q, denom=10**6):
    assert q >= 0
    if q == 0:
        return Q(0)
    k = isqrt(q.numerator * denom * denom // q.denominator)
    if k * k * q.denominator < q.numerator * denom * denom:
        k += 1
    r = Q(k, denom)
    assert r * r >= q
    return r


def quad_min_on_interval(a, b, c, lo, hi):
    """Exact min of a*t^2 + b*t + c on [lo, hi]."""
    vals = [a * lo * lo + b * lo + c, a * hi * hi + b * hi + c]
    if a > 0:
        t0 = -b / (2 * a)
        if lo < t0 < hi:
            vals.append(a * t0 * t0 + b * t0 + c)
    return min(vals)


def verify_p12_barta_q(box, cert):
    """100% exact rational verifier for Tier 3 (P1+P2+Barta+Bernstein) on box."""
    lo, hi = zip(*box)
    mid = tuple((a + b) / 2 for a, b in box)
    rad_half = tuple((b - a) / 2 for a, b in box)

    K_vec = cert["K"]       # 10 Q's
    s_vec = cert["s"]       # 5 Q's
    t_star = cert["t_star"] # 10 Q's
    U_rows = cert["U"]      # list of 5-tuples of Q
    V_rows = cert["V"]      # list of 5-tuples of Q
    d_slopes = cert["d_slopes"] # 10 pairs (di, dj) of Q
    m_vals = cert["m_vals"]     # 10 Q's
    t_cuts = cert["t_cuts"]     # 10 Q's

    K = [[Q(0)] * N for _ in range(N)]
    Tst = [[Q(0)] * N for _ in range(N)]
    for idx, (i, j) in enumerate(PAIRS):
        K[i][j] = K[j][i] = K_vec[idx]
        Tst[i][j] = Tst[j][i] = t_star[idx]

    A_mat = [[sum(row[i] * row[j] for row in U_rows) for j in range(N)] for i in range(N)]
    B_mat = [[sum(row[i] * row[j] for row in V_rows) for j in range(N)] for i in range(N)]

    const = -sum(A_mat[i][i] + B_mat[i][i] for i in range(N))
    line = [Q(-Z)] * N

    # Active electrons & exact Barta centering
    c_lo = [Q(0)] * N
    c_hi = [Q(0)] * N
    for m in range(N):
        active = (s_vec[m] != 0) or any(K[m][j] != 0 for j in range(N))
        if not active:
            continue
        assert lo[m] > 0, f"Active electron {m} has lo=0"
        c_lo[m] = THETA * (1 + BETA / (hi[m] * hi[m])) / 2
        c_hi[m] = THETA * (1 + BETA / (lo[m] * lo[m])) / 2
        c_mid = THETA * (1 + BETA / (mid[m] * mid[m])) / 2

        # e_m = -(sum_j K_mj^2 + s_m^2 + 2*(1-s_m)*sum_j K_mj*t*_mj + 2*sum_{i<j != m} K_mi*K_mj*t*_ij)
        em = -(sum(K[m][j] ** 2 for j in range(N)) + s_vec[m] ** 2
               + 2 * (1 - s_vec[m]) * sum(K[m][j] * Tst[m][j] for j in range(N) if j != m)
               + 2 * sum(K[m][i] * K[m][j] * Tst[i][j] for i, j in PAIRS if i != m and j != m))
        if em >= 0:
            slope = -em * THETA * BETA / (mid[m] ** 3)
            const += em * c_mid - slope * mid[m]
            line[m] += slope
        else:
            if hi[m] > lo[m]:
                slope = em * (c_lo[m] - c_hi[m]) / (hi[m] - lo[m])
                const += em * c_hi[m] - slope * lo[m]
                line[m] += slope
            else:
                const += em * c_lo[m]

    # Pair bounds
    for idx, (i, j) in enumerate(PAIRS):
        # Compute exact [gamma_lo, gamma_hi]
        g_lo, g_hi = Q(0), Q(0)
        for m in range(N):
            if m == i:
                pi = -2 * (1 - s_vec[i]) * K[i][j]
            elif m == j:
                pi = -2 * (1 - s_vec[j]) * K[i][j]
            else:
                pi = -2 * K[m][i] * K[m][j]
            if pi != 0:
                p1, p2 = pi * c_lo[m], pi * c_hi[m]
                g_lo += min(p1, p2)
                g_hi += max(p1, p2)

        di, dj = d_slopes[idx]
        m_ij = m_vals[idx]
        t_cut = t_cuts[idx]
        Aij, Bij = A_mat[i][j], B_mat[i][j]
        ts = t_star[idx]

        ri, rj = mid[i], mid[j]
        wi, wj = rad_half[i], rad_half[j]
        A0 = ri * ri + rj * rj + BETA

        # Region I: t in [-1, t_cut]
        d_sq_min = ri * ri + rj * rj - 2 * ri * rj * t_cut
        assert d_sq_min > 0
        d_min = sqrt_lo_q(d_sq_min)
        d_max = ri + rj
        assert d_min > 0 and d_min <= d_max

        # t(d) = (ri^2 + rj^2)/(2*ri*rj) - d^2/(2*ri*rj)
        inv2rr = Q(1) / (2 * ri * rj)
        t_poly = [(ri * ri + rj * rj) * inv2rr, Q(0), -inv2rr]
        t2_poly = poly_add(poly_scale(poly_mul(t_poly, t_poly), Q(3)), [Q(-1)])  # 3*t^2 - 1

        gammas = [g_lo] if g_lo == g_hi else [g_lo, g_hi]
        corners = [(u, v) for u in ({-wi, wi}) for v in ({-wj, wj})]

        for gam in gammas:
            ang_t = poly_add(
                poly_scale(t_poly, gam - 2 * Aij),
                poly_scale(t2_poly, -Bij),
                [-gam * ts - m_ij],
            )
            for u, v in corners:
                # Exact AM-GM + convexity of A^(2/3):
                # 2*d^3*(f0 + gi*u + gj*v - A0*(u^2 + v^2 - 2*u*v*t(d))/(2*d^3))
                # Note 2*u*v*t(d) = u*v*(ri^2+rj^2)/(ri*rj) - u*v/(ri*rj)*d^2
                # So -A0*(u^2+v^2-2*u*v*t(d)) = -A0*(u^2+v^2 - u*v*(ri^2+rj^2)/(ri*rj)) - A0*u*v/(ri*rj)*d^2
                uv_rr = u * v / (ri * rj)
                c0_f = (-A0 / ri * (ri * ri - rj * rj) * u
                        - A0 / rj * (rj * rj - ri * ri) * v
                        - A0 * (u * u + v * v - uv_rr * (ri * ri + rj * rj)))
                c2_f = 2 * A0 + (4 * ri - A0 / ri) * u + (4 * rj - A0 / rj) * v - A0 * uv_rr
                lin_shift = -di * (ri + u) - dj * (rj + v)
                poly_deg4 = poly_add(ang_t, [lin_shift])
                poly_full = poly_add([c0_f, Q(0), c2_f], [Q(0), Q(0), Q(0)] + poly_scale(poly_deg4, Q(2)))
                assert bernstein_nonneg(poly_full, d_min, d_max, max_depth=8), f"Bernstein fail pair {(i,j)} corner {(u,v)}"

        # Region II: t in [t_cut, 1] (only if t_cut < 1)
        if t_cut < 1:
            gap_max = max(abs(hi[i] - lo[j]), abs(hi[j] - lo[i]))
            D_max_sq = gap_max * gap_max + 2 * hi[i] * hi[j] * (1 - t_cut)
            D_max = sqrt_hi_q(D_max_sq)
            f_min_close = (lo[i] * lo[i] + lo[j] * lo[j] + BETA) / D_max
            lin_pen = max(di * lo[i], di * hi[i]) + max(dj * lo[j], dj * hi[j])
            for gam in gammas:
                # min of -3*Bij*t^2 + (gam - 2*Aij)*t + (Bij - gam*ts) on [t_cut, 1]
                qmin = quad_min_on_interval(-3 * Bij, gam - 2 * Aij, Bij - gam * ts, t_cut, Q(1))
                assert f_min_close + qmin - lin_pen >= m_ij, f"Close fail pair {(i,j)}: {float(f_min_close + qmin - lin_pen)} < {float(m_ij)}"

        const += m_ij
        line[i] += di
        line[j] += dj

    total = const + sum(min_1d_q(i, lo[i], hi[i], line[i]) for i in range(N))
    return total


def propose_p12_cert(box):
    """Numerical proposal of exact-rational Tier-3 certificate for a 5-radius box."""
    lo_f = np.array([float(a) for a, _ in box])
    hi_f = np.array([float(b) for _, b in box])
    mid_f = 0.5 * (lo_f + hi_f)
    w_f = 0.5 * (hi_f - lo_f)
    beta_f, theta_f = float(BETA), float(THETA)

    # Solve point dual at midpoint
    ang, _, x = sp.p12_angular_bound_and_grad(mid_f, beta_f, theta_f, rank=5, exact=False)
    nr = 5 * N
    U_raw = x[:nr].reshape(5, N)
    V_raw = x[nr:2 * nr].reshape(5, N)
    c_mid = 0.5 * theta_f * (1.0 + beta_f / (mid_f * mid_f))
    sc_s = np.sqrt(c_mid)
    sc_k = np.sqrt(c_mid[sp.II] + c_mid[sp.JJ])
    s_raw = x[2 * nr:2 * nr + N] / sc_s
    k_raw = x[2 * nr + N:2 * nr + N + 10] / sc_k

    # Zero out any electron with lo == 0
    for m in range(N):
        if box[m][0] == 0:
            s_raw[m] = 0.0
            for idx, (i, j) in enumerate(PAIRS):
                if i == m or j == m:
                    k_raw[idx] = 0.0

    # Compress A and B to low-rank eigendecomposition (drop tiny eigenvalues < 1e-4)
    def compress_psd(M_raw, tol=1e-4):
        M = M_raw.T @ M_raw
        vals, vecs = np.linalg.eigh(M)
        rows = []
        for val, vec in zip(vals, vecs.T):
            if val > tol:
                rows.append(np.sqrt(val) * vec)
        return rows

    U_comp = compress_psd(U_raw, tol=1e-4)
    V_comp = compress_psd(V_raw, tol=1e-4)

    def rq(val, den=10000):
        return Q(round(float(val) * den), den)

    K_q = [rq(k, 10000) for k in k_raw]
    s_q = [rq(s, 10000) for s in s_raw]
    U_q = [tuple(rq(v, 10000) for v in row) for row in U_comp]
    V_q = [tuple(rq(v, 10000) for v in row) for row in V_comp]

    # Recompute float A, B, K, c_lo, c_hi to find t_star, d_slopes, t_cuts, m_vals
    K_f = np.zeros((N, N))
    for idx, (i, j) in enumerate(PAIRS):
        K_f[i, j] = K_f[j, i] = float(K_q[idx])
    s_f = np.array([float(v) for v in s_q])
    A_f = sum(np.outer([float(v) for v in r], [float(v) for v in r]) for r in U_q) if U_q else np.zeros((N, N))
    B_f = sum(np.outer([float(v) for v in r], [float(v) for v in r]) for r in V_q) if V_q else np.zeros((N, N))

    c_lo_f = np.zeros(N); c_hi_f = np.zeros(N)
    for m in range(N):
        if s_f[m] != 0 or np.any(K_f[m] != 0):
            c_lo_f[m] = 0.5 * theta_f * (1.0 + beta_f / (hi_f[m] ** 2))
            c_hi_f[m] = 0.5 * theta_f * (1.0 + beta_f / (lo_f[m] ** 2))

    # Find t_star and slopes at midpoint
    ts_grid = np.linspace(-1.0, 1.0, 201)
    t_star_q = []
    d_slopes_q = []
    t_cuts_q = []
    m_vals_q = []

    for idx, (i, j) in enumerate(PAIRS):
        # midpoint gamma
        g_mid = -2.0 * (c_mid[i] * (1 - s_f[i]) + c_mid[j] * (1 - s_f[j])) * K_f[i, j]
        for m in range(N):
            if m != i and m != j:
                g_mid -= 2.0 * c_mid[m] * K_f[m, i] * K_f[m, j]
        g_lo_f, g_hi_f = 0.0, 0.0
        for m in range(N):
            pi = (-2.0 * (1 - s_f[i]) * K_f[i, j] if m == i else
                  -2.0 * (1 - s_f[j]) * K_f[i, j] if m == j else
                  -2.0 * K_f[m, i] * K_f[m, j])
            if pi != 0:
                g_lo_f += min(pi * c_lo_f[m], pi * c_hi_f[m])
                g_hi_f += max(pi * c_lo_f[m], pi * c_hi_f[m])

        ri, rj = mid_f[i], mid_f[j]
        wi, wj = w_f[i], w_f[j]
        A0 = ri * ri + rj * rj + beta_f
        ds = np.sqrt(np.maximum(1e-24, ri * ri + rj * rj - 2.0 * ri * rj * ts_grid))
        phi = A0 / ds + (g_mid - 2.0 * A_f[i, j]) * ts_grid - B_f[i, j] * (3.0 * ts_grid * ts_grid - 1.0)
        kmin = int(np.argmin(phi))
        t_st = float(ts_grid[kmin])
        t_star_q.append(rq(t_st, 1000))
        t_st_f = float(t_star_q[-1])

        # Exact midpoint partial derivatives at t = t_st
        d0 = math.sqrt(max(1e-24, ri * ri + rj * rj - 2.0 * ri * rj * t_st_f))
        gi_st = 2.0 * ri / d0 - A0 * (ri - rj * t_st_f) / (d0 ** 3)
        gj_st = 2.0 * rj / d0 - A0 * (rj - ri * t_st_f) / (d0 ** 3)
        di_q, dj_q = rq(gi_st, 10000), rq(gj_st, 10000)
        d_slopes_q.append((di_q, dj_q))
        di_f, dj_f = float(di_q), float(dj_q)

        # Search best t_cut from candidates using exact AM-GM+convexity remainder
        best_m = -1e30
        best_tc = Q(1)
        cands = [Q(1)] if abs(ri - rj) > 1e-6 * (ri + rj) else []
        cands.extend([Q(k, 20) for k in (19, 18, 17, 16, 15, 14, 12, 10, 8, 5, 0)])
        gap_max = max(abs(hi_f[i] - lo_f[j]), abs(hi_f[j] - lo_f[i]))
        lin_pen = max(di_f * lo_f[i], di_f * hi_f[i]) + max(dj_f * lo_f[j], dj_f * hi_f[j])
        corners_f = [(-wi, -wj), (-wi, wj), (wi, -wj), (wi, wj)]
        for tc in cands:
            tcf = float(tc)
            d_sq_min = ri * ri + rj * rj - 2.0 * ri * rj * tcf
            if d_sq_min <= 1e-12:
                continue
            d_lo = math.sqrt(d_sq_min)
            d_hi = ri + rj
            d_pts = np.linspace(d_lo, d_hi, 121)
            t_pts = (ri * ri + rj * rj - d_pts * d_pts) / (2.0 * ri * rj)
            t2_pts = 3.0 * t_pts * t_pts - 1.0
            gi_pts = 2.0 * ri / d_pts - A0 * (ri * ri - rj * rj + d_pts * d_pts) / (2.0 * ri * d_pts ** 3)
            gj_pts = 2.0 * rj / d_pts - A0 * (rj * rj - ri * ri + d_pts * d_pts) / (2.0 * rj * d_pts ** 3)
            m_reg1 = 1e30
            for gam in (g_lo_f, g_hi_f):
                base_p = A0 / d_pts + (gam - 2.0 * A_f[i, j]) * t_pts - B_f[i, j] * t2_pts - gam * t_st_f - di_f * ri - dj_f * rj
                for u, v in corners_f:
                    rem = A0 * (u * u + v * v - 2.0 * u * v * t_pts) / (2.0 * d_pts ** 3)
                    val_p = base_p + (gi_pts - di_f) * u + (gj_pts - dj_f) * v - rem
                    m_reg1 = min(m_reg1, float(np.min(val_p)))
            m_tot = m_reg1
            if tc < 1:
                D_max = math.sqrt(gap_max * gap_max + 2.0 * hi_f[i] * hi_f[j] * (1.0 - tcf))
                f_close = (lo_f[i] ** 2 + lo_f[j] ** 2 + beta_f) / D_max
                m_reg2 = 1e30
                for gam in (g_lo_f, g_hi_f):
                    # min of -3*Bij*t^2 + (gam - 2*Aij)*t + Bij - gam*t_st on [tcf, 1]
                    a2, b2, c2 = -3.0 * B_f[i, j], gam - 2.0 * A_f[i, j], B_f[i, j] - gam * t_st_f
                    qv = min(a2 * tcf * tcf + b2 * tcf + c2, a2 + b2 + c2)
                    if a2 > 0:
                        t0 = -b2 / (2.0 * a2)
                        if tcf < t0 < 1.0:
                            qv = min(qv, a2 * t0 * t0 + b2 * t0 + c2)
                    m_reg2 = min(m_reg2, f_close + qv - lin_pen)
                m_tot = min(m_tot, m_reg2)
            if m_tot > best_m:
                best_m = m_tot
                best_tc = tc
        t_cuts_q.append(best_tc)
        # Round m_ij slightly down for safety margin on Bernstein
        m_vals_q.append(Q(math.floor((best_m - 1e-4) * 10000), 10000))

    return dict(K=K_q, s=s_q, t_star=t_star_q, U=U_q, V=V_q,
                d_slopes=d_slopes_q, m_vals=m_vals_q, t_cuts=t_cuts_q)


def main():
    test_centers = [
        ("worst_r", [0.43, 0.448, 2.195, 2.57, 2.583]),
        ("5D_orth", [0.779, 0.779, 0.779, 0.779, 0.991]),
        ("equi_1",  [1.0, 1.0, 1.0, 1.0, 1.0]),
    ]
    for name, center in test_centers:
        r_c = np.array(center)
        ang_pt, _, _ = sp.p12_angular_bound_and_grad(r_c, float(BETA), float(THETA), rank=5, exact=True)
        rb_pt = -3 * sum(center) - sum(float(screen_q(Q(str(x)))) for x in center) + float(sp.moment_sharp(r_c[:2], np.array([float(x) for x in B_MOM]), np.array([float(x) for x in D_MOM])) @ np.array([float(x) for x in RATE]))
        pt_val = rb_pt + ang_pt
        print(f"\n=== {name} (midpoint exact P1+P2 = {pt_val:.5f}, target = {float(TARGET):.2f}, slack = {pt_val - float(TARGET):+.5f}) ===")
        for rel in (0.12, 0.06, 0.03, 0.015):
            box = tuple((Q(round(x * (1 - rel) * 1000), 1000), Q(round(x * (1 + rel) * 1000), 1000)) for x in center)
            t0 = time.monotonic()
            cert = propose_p12_cert(box)
            t1 = time.monotonic()
            val = verify_p12_barta_q(box, cert)
            t2 = time.monotonic()
            print(f"  rel=+/-{rel*100:4.1f}%  exact_Q_bound={float(val):9.5f}  loss={pt_val - float(val):7.5f}  slack={float(val - TARGET):+8.5f}  rank(U,V)=({len(cert['U'])},{len(cert['V'])})  prop={1e3*(t1-t0):.1f}ms  ver={1e3*(t2-t1):.1f}ms")


if __name__ == "__main__":
    main()
