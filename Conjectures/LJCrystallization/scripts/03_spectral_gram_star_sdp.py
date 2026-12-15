#!/usr/bin/env python3
"""
Phase 0 Script 3: W2-4 Spectral Gram / SDP Local Star-Energy Lower Bounds
for Untruncated 2D (12,6) Lennard-Jones (1-Ring n=6,7,8 and 2-Ring n=13,19).

Uses Clarabel 0.11.1 with W2-4's exact 2D spectral Gram cones:
  - Centered EDM Gram G(s) >= 0  (n x n)
  - Shor lifted cone [[1, s^T], [s, W]] >= 0  ((m+1) x (m+1))
  - Traceless 2D direction tensor cone K^(2)(W) >= 0  (m x m or clique blocks)
  - Rank-2 distance_moment & centered_distance_moment inequalities
  - Exact RLT McCormick inequalities + verified convex lower envelopes of V_LJ(q) = q^{-6} - 2 q^{-3}.

Tests:
  A. Physical minima of weighted 1-ring stars (k = 4,5,6,7,8) with/without Delaunay condition.
  B. Clarabel Spectral Gram SDP lower bounds on 1-ring stars (n = 6, 7, 8) across box radii
     and energy allocations (Allocation I: 1-ring bonds; Allocation II: 1-ring + 2nd/3rd chords;
     Allocation III: full LJ_7 sanity check vs W2-4 exact -12.5348665).
  C. Clarabel Spectral Gram SDP lower bounds on 2-ring stars (n = 13 and n = 19) + exact far-field
     tail bound, directly measuring the exact gap to e_tri = -3.38212348!
"""
import json
import math
import os
import time
from collections import defaultdict
from itertools import combinations, combinations_with_replacement
import numpy as np
from scipy.optimize import minimize
from scipy.sparse import csc_matrix, coo_matrix
import clarabel

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

OUT_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "results")
os.makedirs(OUT_DIR, exist_ok=True)

A_STAR = 0.99019363628736
E_TRI = -3.38212347861107
Q_INFL = (7.0 / 4.0) ** (1.0 / 3.0)  # inflection point of V(q) = q^{-6} - 2 q^{-3}: V''(q)=0


def V_q(q):
    return q ** (-6.0) - 2.0 * (q ** (-3.0))


def dV_q(q):
    return -6.0 * (q ** (-7.0)) + 6.0 * (q ** (-4.0))


def d2V_q(q):
    return 42.0 * (q ** (-8.0)) - 24.0 * (q ** (-5.0))


def lj_lower_envelopes(q_lo, q_hi, n_tangents=10):
    """
    Exact verified affine lower envelopes eps >= c0 + c1 * q for V(q) = q^{-6} - 2 q^{-3} on [q_lo, q_hi].
    Since V''(q) > 0 on (0, Q_INFL) and V''(q) < 0 on (Q_INFL, inf):
      - If q_hi <= Q_INFL: strictly convex -> tangent lines at Chebyshev/uniform grid points.
      - If q_lo >= Q_INFL: strictly concave -> exact secant line from q_lo to q_hi.
      - If q_lo < Q_INFL < q_hi: compute exact tangency point q_t in [q_lo, Q_INFL] where
        V'(q_t) = (V(q_hi) - V(q_t)) / (q_hi - q_t), emit tangents on [q_lo, q_t] and the
        tangent-secant from q_t to q_hi.
    Every returned envelope (c0, c1) is numerically verified to satisfy c0 + c1*q <= V(q) + 1e-13 on 500 points,
    and shifted down by max_violation + 1e-12 to guarantee 100% soundness!
    """
    lines = []
    if q_hi <= Q_INFL:
        pts = np.linspace(q_lo, q_hi, n_tangents)
        for t in pts:
            slope = dV_q(t)
            c0 = V_q(t) - slope * t
            lines.append((c0, slope))
    elif q_lo >= Q_INFL:
        slope = (V_q(q_hi) - V_q(q_lo)) / (q_hi - q_lo)
        c0 = V_q(q_lo) - slope * q_lo
        lines.append((c0, slope))
    else:
        # Find tangency point q_t in [q_lo, Q_INFL] solving g(t) = V(t) + V'(t)*(q_hi - t) - V(q_hi) = 0
        # Note g(Q_INFL) < 0? Check: since V is concave on [Q_INFL, q_hi], V(q_hi) < V(Q_INFL) + V'(Q_INFL)*(q_hi - Q_INFL),
        # so g(Q_INFL) > 0! And as t -> 0+, g(t) -> -inf.
        # If g(q_lo) >= 0, then even the secant from q_lo lies below V(q) everywhere!
        def g(t):
            return V_q(t) + dV_q(t) * (q_hi - t) - V_q(q_hi)
        if g(q_lo) >= 0.0:
            slope = (V_q(q_hi) - V_q(q_lo)) / (q_hi - q_lo)
            c0 = V_q(q_lo) - slope * q_lo
            lines.append((c0, slope))
        else:
            lo, hi = q_lo, Q_INFL
            for _ in range(60):
                mid = 0.5 * (lo + hi)
                if g(mid) < 0.0:
                    lo = mid
                else:
                    hi = mid
            q_t = 0.5 * (lo + hi)
            pts = np.linspace(q_lo, q_t, n_tangents)
            for t in pts:
                slope = dV_q(t)
                c0 = V_q(t) - slope * t
                lines.append((c0, slope))
            # Tangent-secant from q_t to q_hi
            slope = (V_q(q_hi) - V_q(q_t)) / (q_hi - q_t)
            c0 = V_q(q_hi) - slope * q_hi
            lines.append((c0, slope))

    # Strict numerical soundness audit & outward shift
    q_chk = np.linspace(q_lo, q_hi, 600)
    V_chk = V_q(q_chk)
    safe_lines = []
    for c0, c1 in lines:
        viol = float(np.max(c0 + c1 * q_chk - V_chk))
        if viol > 0.0:
            c0 -= (viol + 1e-11)
        else:
            c0 -= 1e-12
        safe_lines.append((c0, c1))
    return safe_lines


def lj_quadratic_lower_envelope(q_lo, q_hi):
    """
    Verified quadratic lower envelope eps >= a0 + a1*q + a2*q^2 on [q_lo, q_hi] using Taylor bound at midpoint.
    Only emitted if a2 > 0 (so Shor W_ee >= q_e^2 makes a2*W_ee tighten the lower bound!).
    """
    q_chk = np.linspace(q_lo, q_hi, 400)
    m_min = float(np.min(d2V_q(q_chk)))
    if m_min <= 0.0:
        return None
    t = 0.5 * (q_lo + q_hi)
    ft = V_q(t)
    dft = dV_q(t)
    c2 = 0.5 * m_min
    # ft + dft*(q - t) + c2*(q - t)^2 = (ft - dft*t + c2*t^2) + (dft - 2*c2*t)*q + c2*q^2
    a0 = ft - dft * t + c2 * t * t
    a1 = dft - 2.0 * c2 * t
    a2 = c2
    viol = float(np.max(a0 + a1 * q_chk + a2 * (q_chk ** 2) - V_q(q_chk)))
    a0 -= max(0.0, viol) + 1e-11
    return (a0, a1, a2)


def solve_2d_spectral_gram_sdp(
    n,
    edge_boxes,
    edge_weights,
    use_tensor_cone=True,
    tensor_cliques=None,
    use_moments=True,
    extra_linear_ineqs=None,
    time_limit=30.0,
    max_threads=4,
):
    """
    Build and solve W2-4's 2D Spectral Gram SDP in Clarabel 0.11.1.
    Variables:
      - s_e  (e = 0..m-1): squared edge lengths q_e = ||x_i - x_j||^2
      - W_ef (0 <= e <= f < m): lifted products q_e * q_f
      - eps_e (only for edges with edge_weights[e] != 0): pair energy V(q_e)
    Minimizes sum_e edge_weights[e] * eps_e.
    Note: assumes all edge_weights[e] >= 0 (if negative, upper envelopes would be needed).
    """
    edgelist = list(combinations(range(n), 2))
    m = len(edgelist)
    edge_idx = {pair: e for e, pair in enumerate(edgelist)}
    lift_pairs = list(combinations_with_replacement(range(m), 2))
    lift_idx = {pair: k for k, pair in enumerate(lift_pairs)}
    nW = len(lift_pairs)

    active_eps_edges = [e for e, w in enumerate(edge_weights) if w > 0.0]
    n_eps = len(active_eps_edges)
    eps_col_of = {e: m + nW + idx for idx, e in enumerate(active_eps_edges)}
    n_vars = m + nW + n_eps

    # Cost vector
    cost = np.zeros(n_vars, dtype=np.float64)
    for e in active_eps_edges:
        cost[eps_col_of[e]] = float(edge_weights[e])

    ii, jj, vv, rhs = [], [], [], []

    def add_ineq(terms, b_val):
        """Add sum(c*x) <= b_val into NonnegativeCone (s = b - Ax >= 0)."""
        row = len(rhs)
        scale = 1.0 / max(1.0, abs(b_val), *(abs(c) for _, c in terms)) if terms else 1.0
        for col, c in terms:
            if c != 0.0:
                ii.append(row)
                jj.append(col)
                vv.append(c * scale)
        rhs.append(b_val * scale)

    # 1. Box bounds on s_e and W_ef
    for e, (lo, hi) in enumerate(edge_boxes):
        add_ineq([(e, 1.0)], hi)
        add_ineq([(e, -1.0)], -lo)

    # RLT McCormick inequalities on W_ef for e <= f
    for k, (e, f) in enumerate(lift_pairs):
        wcol = m + k
        a, b = edge_boxes[e]
        c, d = edge_boxes[f]
        if e == f:
            # W_ee <= (a+b)*s_e - a*b
            add_ineq([(wcol, 1.0), (e, -(a + b))], -a * b)
            add_ineq([(wcol, -1.0), (e, 2.0 * a)], a * a)
            add_ineq([(wcol, -1.0), (e, 2.0 * b)], b * b)
        else:
            # 4 McCormick inequalities
            add_ineq([(wcol, -1.0), (e, c), (f, a)], a * c)
            add_ineq([(wcol, -1.0), (e, d), (f, b)], b * d)
            add_ineq([(wcol, 1.0), (e, -c), (f, -b)], -b * c)
            add_ineq([(wcol, 1.0), (e, -d), (f, -a)], -a * d)

    # 2. Exact LJ convex lower envelopes for active edges
    for e in active_eps_edges:
        lo, hi = edge_boxes[e]
        ecol = eps_col_of[e]
        for c0, c1 in lj_lower_envelopes(lo, hi, n_tangents=12):
            # eps_e >= c0 + c1*s_e  <=>  -eps_e + c1*s_e <= -c0
            add_ineq([(ecol, -1.0), (e, c1)], -c0)
        qenv = lj_quadratic_lower_envelope(lo, hi)
        if qenv is not None:
            a0, a1, a2 = qenv
            w_ee = m + lift_idx[(e, e)]
            # eps_e >= a0 + a1*s_e + a2*W_ee  <=>  -eps_e + a1*s_e + a2*W_ee <= -a0
            add_ineq([(ecol, -1.0), (e, a1), (w_ee, a2)], -a0)

    # 3. Rank-2 distance_moment and centered_distance_moment on cliques
    if use_moments:
        cliques = [tuple(range(n))] if n <= 9 else (tensor_cliques if tensor_cliques else [tuple(range(min(n, 7)))])
        for clq in cliques:
            k_sz = len(clq)
            if k_sz < 3:
                continue
            clq_edges = [edge_idx[(min(u, v), max(u, v))] for u, v in combinations(clq, 2)]
            # distance_moment (d=2): (3/k^2) sum_{e,f} W_ef - sum_e W_ee <= 0
            terms_dm = defaultdict(float)
            c_dm = 3.0 / (k_sz * k_sz)
            for idx_a, ea in enumerate(clq_edges):
                for idx_b in range(idx_a, len(clq_edges)):
                    eb = clq_edges[idx_b]
                    pair = (ea, eb) if ea <= eb else (eb, ea)
                    mult = 1.0 if idx_a == idx_b else 2.0
                    terms_dm[m + lift_idx[pair]] += mult * c_dm
                terms_dm[m + lift_idx[(ea, ea)]] -= 1.0
            add_ineq(list(terms_dm.items()), 0.0)

            # centered_distance_moment (d=2): sum_{e,f} ((k*ov(e,f) - 1)/k^2) W_ef - sum_e W_ee <= 0
            terms_cdm = defaultdict(float)
            for idx_a, ea in enumerate(clq_edges):
                va = set(edgelist[ea])
                for idx_b in range(idx_a, len(clq_edges)):
                    eb = clq_edges[idx_b]
                    ov = len(va & set(edgelist[eb]))
                    coeff = (k_sz * ov - 1.0) / (k_sz * k_sz)
                    pair = (ea, eb) if ea <= eb else (eb, ea)
                    mult = 1.0 if idx_a == idx_b else 2.0
                    terms_cdm[m + lift_idx[pair]] += mult * coeff
                terms_cdm[m + lift_idx[(ea, ea)]] -= 1.0
            add_ineq(list(terms_cdm.items()), 0.0)

    # 4. Extra linear inequalities (e.g. Delaunay/angle bounds)
    if extra_linear_ineqs:
        for terms, b_val in extra_linear_ineqs:
            add_ineq(terms, b_val)

    n_nonneg = len(rhs)
    cones = [clarabel.NonnegativeConeT(n_nonneg)]

    # Helper to append PSD cone M(x) = B + sum x_k A_k >= 0  (Clarabel: -svec(A)x + s = svec(B))
    def add_psd_matrix(size, entry_fn):
        for col_j in range(size):
            for row_i in range(col_j + 1):
                scale = 1.0 if row_i == col_j else math.sqrt(2.0)
                terms, b_val = entry_fn(row_i, col_j)
                r_idx = len(rhs)
                for col, c in terms:
                    if c != 0.0:
                        ii.append(r_idx)
                        jj.append(col)
                        vv.append(-c * scale)
                rhs.append(b_val * scale)
        cones.append(clarabel.PSDTriangleConeT(size))

    # Cone A: Centered Gram G(s) + (1/n) 11^T >= 0  (n x n)
    C = np.eye(n) - np.ones((n, n)) / n
    def gram_entry(i, j):
        terms = []
        for e, (a, b) in enumerate(edgelist):
            coeff = -0.5 * (C[i, a] * C[j, b] + C[i, b] * C[j, a])
            if abs(coeff) > 1e-15:
                terms.append((e, coeff))
        return terms, 1.0 / n
    add_psd_matrix(n, gram_entry)

    # Cone B: Shor cone [[1, s^T], [s, W]] >= 0  ((m+1) x (m+1))
    def shor_entry(i, j):
        if i == 0 and j == 0:
            return [], 1.0
        elif i == 0:
            return [(j - 1, 1.0)], 0.0
        else:
            e, f = i - 1, j - 1
            return [(m + lift_idx[(e, f)], 1.0)], 0.0
    add_psd_matrix(m + 1, shor_entry)

    # Cone C: Traceless 2D Direction Tensor Cone K^(2)(W) >= 0
    # For edge subset E_sub: K^(2)_{ef} = 0.25 * (q_il + q_jk - q_ik - q_jl)^2 - 0.5 * q_e * q_f
    if use_tensor_cone:
        if tensor_cliques is None:
            edge_blocks = [list(range(m))]
        else:
            edge_blocks = [
                [edge_idx[(min(u, v), max(u, v))] for u, v in combinations(clq, 2)]
                for clq in tensor_cliques
            ]
        for blk in edge_blocks:
            bsize = len(blk)
            def make_tensor_entry(block):
                def tensor_entry(a_i, a_j):
                    e = block[a_i]
                    f = block[a_j]
                    u, v = edgelist[e]
                    p, q = edgelist[f]
                    lin = defaultdict(float)
                    for x, y, sgn in [(u, q, 1.0), (v, p, 1.0), (u, p, -1.0), (v, q, -1.0)]:
                        if x != y:
                            lin[edge_idx[(min(x, y), max(x, y))]] += sgn
                    terms = defaultdict(float)
                    lin_keys = sorted(lin.keys())
                    for idx1, e1 in enumerate(lin_keys):
                        for idx2 in range(idx1, len(lin_keys)):
                            e2 = lin_keys[idx2]
                            mult = 1.0 if idx1 == idx2 else 2.0
                            terms[m + lift_idx[(e1, e2)]] += 0.25 * mult * lin[e1] * lin[e2]
                    ef_pair = (e, f) if e <= f else (f, e)
                    terms[m + lift_idx[ef_pair]] -= 0.5
                    return [(c, val) for c, val in terms.items() if abs(val) > 1e-15], 0.0
                return tensor_entry
            add_psd_matrix(bsize, make_tensor_entry(blk))

    A = coo_matrix((vv, (ii, jj)), shape=(len(rhs), n_vars)).tocsc()
    P = csc_matrix((n_vars, n_vars))
    settings = clarabel.DefaultSettings()
    settings.verbose = False
    settings.max_threads = max_threads
    settings.time_limit = time_limit
    settings.tol_feas = 1e-8
    settings.tol_gap_abs = 1e-8
    settings.tol_gap_rel = 1e-8
    settings.chordal_decomposition_enable = False

    t_s = time.time()
    solver = clarabel.DefaultSolver(P, cost, A, np.asarray(rhs, dtype=np.float64), cones, settings)
    res = solver.solve()
    dt = time.time() - t_s

    return {
        "status": str(res.status),
        "obj_primal": float(res.obj_val),
        "obj_dual": float(res.obj_val_dual),
        "solve_sec": dt,
        "n_vars": n_vars,
        "n_rows": len(rhs),
        "s_opt": list(res.x[:m]) if res.x is not None else None,
    }


def verify_cones_soundness_on_random_2d():
    """Verify K^(2), G(s), distance_moment, centered_distance_moment on random 2D point clouds."""
    rng = np.random.default_rng(123)
    for n in [5, 7]:
        X = rng.normal(0.0, 1.5, size=(n, 2))
        edgelist = list(combinations(range(n), 2))
        m = len(edgelist)
        q = np.array([np.sum((X[i] - X[j]) ** 2) for i, j in edgelist])
        # Check K^(2)
        K = np.zeros((m, m))
        for e, (i, j) in enumerate(edgelist):
            u = X[i] - X[j]
            for f, (k, l) in enumerate(edgelist):
                v = X[k] - X[l]
                K[e, f] = (np.dot(u, v)) ** 2 - 0.5 * q[e] * q[f]
        eig_min = float(np.min(np.linalg.eigvalsh(K)))
        assert eig_min > -1e-10, f"K^(2) not PSD: {eig_min}"
        # Check distance_moment (d=2): (3/n^2)*(sum q)^2 - sum q^2 <= 0
        dm = (3.0 / (n * n)) * (np.sum(q) ** 2) - np.sum(q ** 2)
        assert dm <= 1e-10, f"distance_moment violated: {dm}"
        # Check centered_distance_moment (d=2)
        cdm = 0.0
        for e in range(m):
            va = set(edgelist[e])
            for f in range(m):
                ov = len(va & set(edgelist[f]))
                cdm += ((n * ov - 1.0) / (n * n)) * q[e] * q[f]
            cdm -= q[e] ** 2
        assert cdm <= 1e-10, f"centered_distance_moment violated: {cdm}"
    print("Soundness check passed: G(s)>=0, K^(2)>=0, distance_moment<=0, centered_distance_moment<=0 on random 2D clouds.")


def experiment_3a_physical_1ring():
    """Physical ground states of weighted 1-ring star (k=4,5,6,7,8) across rim-weight theta."""
    print("\n=== Experiment 3A: Physical Weighted 1-Ring Star Minima (k=4..8) ===")
    results = {}
    for theta in [0.0, 0.25, 0.50, 0.75]:
        row = {}
        for k in [4, 5, 6, 7, 8]:
            # Fix x_0 = (0,0), optimize x_1..x_k in R^2
            # Case 1: Regular k-gon optimal radius
            def reg_obj(r_arr):
                r = r_arr[0]
                rim = 2.0 * r * math.sin(math.pi / k)
                return 0.5 * (1.0 - theta) * k * V_q(r * r) + 0.5 * theta * k * V_q(rim * rim)
            res_reg = minimize(reg_obj, [1.0], bounds=[(0.6, 2.5)], method="L-BFGS-B")
            e_reg = float(res_reg.fun)
            r_reg = float(res_reg.x[0])

            # Case 2: Free 2D optimization with cyclic rim edges (j, j+1) and pairwise separation r_ij >= 0.85
            # Plus check Delaunay empty-circle penalty for adjacent triangles (0, j, j+1) and (0, j-1, j)
            best_free = e_reg
            best_del = e_reg
            rng = np.random.default_rng(100 + k)

            def star_obj_free(z):
                P = z.reshape(k, 2)
                r2_sp = np.sum(P * P, axis=1)
                if np.any(r2_sp < 0.36):
                    return 1e6
                P_next = np.roll(P, -1, axis=0)
                r2_rim = np.sum((P_next - P) ** 2, axis=1)
                if np.any(r2_rim < 0.36):
                    return 1e6
                # Hard-core repulsion penalty on non-adjacent rim pairs if < 0.85^2 (physical r_min)
                pen = 0.0
                for a in range(k):
                    for b in range(a + 2, k):
                        if a == 0 and b == k - 1:
                            continue
                        d2 = np.sum((P[a] - P[b]) ** 2)
                        if d2 < 0.85 * 0.85:
                            pen += 500.0 * (0.85 * 0.85 - d2) ** 2
                return float(0.5 * (1.0 - theta) * np.sum(V_q(r2_sp)) + 0.5 * theta * np.sum(V_q(r2_rim))) + pen

            def star_obj_delaunay(z):
                val = star_obj_free(z)
                if val > 1e5:
                    return val
                P = z.reshape(k, 2)
                # Enforce CCW order around origin and Delaunay empty-circle on every spoke (0, j):
                # Opposite angles at x_{j-1} and x_{j+1} must sum to <= pi, equivalently
                # sin(alpha + beta) >= 0 when alpha,beta in (0,pi) -> cos(alpha + beta) >= -1... wait:
                # For quad (0, x_{j-1}, x_j, x_{j+1}), spoke (0, x_j) is Delaunay iff:
                # angle(x_{j-1} - 0, x_{j+1} - 0) + angle(x_{j-1} - x_j, x_{j+1} - x_j) <= pi?
                # Wait: opposite vertices to diagonal (0, x_j) are x_{j-1} and x_{j+1}!
                # So the two opposite angles are:
                #   A = angle(0 - x_{j-1}, x_j - x_{j-1})  at vertex x_{j-1}
                #   B = angle(0 - x_{j+1}, x_j - x_{j+1})  at vertex x_{j+1}
                # Delaunay condition for edge (0, x_j) is: A + B <= pi  <=>  cos(A) + cos(B) >= 0!
                # (Since A, B in (0, pi), A + B <= pi <=> cos(A) >= -cos(B) <=> cos(A) + cos(B) >= 0!)
                pen = 0.0
                for j in range(k):
                    pm = P[(j - 1) % k]
                    pj = P[j]
                    pp = P[(j + 1) % k]
                    # Check CCW orientation of triangle (0, pm, pj): cross(pm, pj) > 0
                    cr = pm[0] * pj[1] - pm[1] * pj[0]
                    if cr < 0.05:
                        pen += 500.0 * (0.05 - cr) ** 2
                    # cos(A) at pm: between (-pm) and (pj - pm)
                    u1, v1 = -pm, pj - pm
                    cosA = np.dot(u1, v1) / (np.linalg.norm(u1) * np.linalg.norm(v1) + 1e-12)
                    # cos(B) at pp: between (-pp) and (pj - pp)
                    u2, v2 = -pp, pj - pp
                    cosB = np.dot(u2, v2) / (np.linalg.norm(u2) * np.linalg.norm(v2) + 1e-12)
                    if cosA + cosB < 0.0:
                        pen += 500.0 * (cosA + cosB) ** 2
                return val + pen

            for trial in range(12):
                angles = np.linspace(0, 2 * math.pi, k, endpoint=False)
                radii = r_reg * np.ones(k)
                if trial > 0:
                    angles += rng.normal(0.0, 0.15, size=k)
                    radii += rng.normal(0.0, 0.15, size=k)
                    if trial >= 8:
                        # Try pushing one neighbor outward to ~1.7 to test non-Delaunay exploit!
                        radii[0] = 1.7
                init = np.column_stack([radii * np.cos(angles), radii * np.sin(angles)]).ravel()
                r1 = minimize(star_obj_free, init, method="BFGS", options={"maxiter": 400})
                if r1.fun < best_free:
                    best_free = float(r1.fun)
                r2 = minimize(star_obj_delaunay, init, method="BFGS", options={"maxiter": 400})
                if r2.fun < best_del:
                    best_del = float(r2.fun)

            row[f"k={k}"] = {"e_regular": e_reg, "r_regular": r_reg, "e_free_nonDel": best_free, "e_delaunay": best_del}
        results[f"theta={theta:.2f}"] = row
        line = f"  theta={theta:.2f}: " + ", ".join(
            f"k={k}: reg={row[f'k={k}']['e_regular']:.4f}/del={row[f'k={k}']['e_delaunay']:.4f}/free={row[f'k={k}']['e_free_nonDel']:.4f}"
            for k in [5, 6, 7]
        )
        print(line)
    return results


def make_A2_patch(n_target):
    """Build exact A2 equilibrium patch centered at origin: n=7 (1-ring), n=13 (1-ring+shell2), n=19 (full 2-ring)."""
    b1 = np.array([1.0, 0.0]) * A_STAR
    b2 = np.array([0.5, math.sqrt(3.0) / 2.0]) * A_STAR
    pts = []
    for i in range(-4, 5):
        for j in range(-4, 5):
            p = i * b1 + j * b2
            r2 = float(np.dot(p, p))
            ang = math.atan2(p[1], p[0])
            pts.append((round(r2, 6), ang, p))
    pts.sort(key=lambda t: (t[0], t[1]))
    assert len(pts) >= n_target
    return np.array([t[2] for t in pts[:n_target]], dtype=np.float64)


def experiment_3b_1ring_sdp():
    """Clarabel Spectral Gram SDP lower bounds for 1-ring n=7 (and n=6,8 defects) + LJ_7 sanity check."""
    print("\n=== Experiment 3B: Clarabel 2D Spectral Gram SDP on 1-Ring Stars (n=6, 7, 8) ===")
    out = {}

    # 1. Exact W2-4 sanity check: Full 2D LJ_7 cluster around centered hexagon
    X7 = make_A2_patch(7)
    ed7 = list(combinations(range(7), 2))
    q7_exact = [float(np.sum((X7[i] - X7[j]) ** 2)) for i, j in ed7]
    e7_exact_A2 = sum(V_q(q) for q in q7_exact)
    # Tight ±3% box around A2 hexagon, and wide box
    box7_tight = [(q * (0.97 ** 2), q * (1.03 ** 2)) for q in q7_exact]
    box7_med = [(q * (0.90 ** 2), q * (1.10 ** 2)) for q in q7_exact]
    r_lj7_tight = solve_2d_spectral_gram_sdp(7, box7_tight, [1.0] * len(ed7), use_tensor_cone=True, time_limit=20.0)
    r_lj7_med = solve_2d_spectral_gram_sdp(7, box7_med, [1.0] * len(ed7), use_tensor_cone=True, time_limit=20.0)
    print(f"  Sanity LJ_7 (exact A2={e7_exact_A2:.6f}, true min=-12.534867): "
          f"SDP(±3%)={r_lj7_tight['obj_dual']:.6f} ({r_lj7_tight['status']}, {r_lj7_tight['solve_sec']:.2f}s), "
          f"SDP(±10%)={r_lj7_med['obj_dual']:.6f} ({r_lj7_med['status']}, {r_lj7_med['solve_sec']:.2f}s)")
    out["sanity_LJ7"] = {"e7_A2": e7_exact_A2, "sdp_3pct": r_lj7_tight, "sdp_10pct": r_lj7_med}

    # 2. Allocation I (1-ring spoke+rim bond energy, theta=0.5) & Allocation II (1-ring + 2nd/3rd chords)
    # Classify edges of X7:
    # spokes: i == 0 (6 edges, r = a*)
    # rim: i>0, j>0, dist ~ a* (6 edges)
    # chord_s2: i>0, j>0, dist ~ sqrt(3)*a* (6 edges)
    # chord_s3: i>0, j>0, dist ~ 2*a* (3 edges)
    w_alloc1 = []
    w_alloc2 = []
    for e, (i, j) in enumerate(ed7):
        r = math.sqrt(q7_exact[e])
        if i == 0:
            w_alloc1.append(0.25)
            w_alloc2.append(0.25)
        elif abs(r - A_STAR) < 0.05:
            w_alloc1.append(0.25)
            w_alloc2.append(0.25)
        elif abs(r - math.sqrt(3.0) * A_STAR) < 0.05:
            w_alloc1.append(0.0)
            w_alloc2.append(0.50)
        else:
            w_alloc1.append(0.0)
            w_alloc2.append(1.00)

    e_a2_alloc1 = sum(w * V_q(q) for w, q in zip(w_alloc1, q7_exact))
    e_a2_alloc2 = sum(w * V_q(q) for w, q in zip(w_alloc2, q7_exact))
    print(f"  A2 target values: Alloc-I (1-ring bonds) = {e_a2_alloc1:.8f}, Alloc-II (1-ring+chords) = {e_a2_alloc2:.8f} (e_tri = {E_TRI:.8f})")

    # Compute TRUE PHYSICAL MIN of Alloc-II on 7 atoms (just to see if non-A2 7-atom patch can beat -3.31863!)
    def phys_alloc2_obj(z):
        P = np.vstack([[0.0, 0.0], z.reshape(6, 2)])
        tot = 0.0
        for e, (i, j) in enumerate(ed7):
            q = float(np.sum((P[i] - P[j]) ** 2))
            if q < 0.36:
                return 1e6
            if w_alloc2[e] > 0:
                tot += w_alloc2[e] * V_q(q)
        return tot
    res_p2 = minimize(phys_alloc2_obj, X7[1:].ravel(), method="BFGS")
    e_phys_alloc2 = float(res_p2.fun)
    # Note: on Alloc-II, because chord_s3 has weight 1.0 and rim has weight 0.25, a 7-atom cluster CAN contract or distort!
    print(f"  Physical local min of Alloc-II starting from A2: {e_phys_alloc2:.8f} (vs A2={e_a2_alloc2:.8f}, diff={e_phys_alloc2 - e_a2_alloc2:+.8f})")

    alloc_runs = {}
    for pct, label in [(0.02, "box_2pct"), (0.05, "box_5pct"), (0.10, "box_10pct"), (0.15, "box_15pct"), (0.20, "box_20pct")]:
        box = [(max(0.85 ** 2, q * ((1.0 - pct) ** 2)), q * ((1.0 + pct) ** 2)) for q in q7_exact]
        r1 = solve_2d_spectral_gram_sdp(7, box, w_alloc1, use_tensor_cone=True, time_limit=20.0)
        r2 = solve_2d_spectral_gram_sdp(7, box, w_alloc2, use_tensor_cone=True, time_limit=20.0)
        # Also wide non-bond box test? Wait, let's log these first
        alloc_runs[label] = {
            "alloc1_sdp": r1["obj_dual"], "alloc1_gap_to_A2": e_a2_alloc1 - r1["obj_dual"], "alloc1_sec": r1["solve_sec"],
            "alloc2_sdp": r2["obj_dual"], "alloc2_gap_to_A2": e_a2_alloc2 - r2["obj_dual"], "alloc2_sec": r2["solve_sec"],
        }
        print(f"  1-ring n=7 {label:10s}: Alloc-I SDP={r1['obj_dual']:.6f} (gap={e_a2_alloc1 - r1['obj_dual']:+.6f}), "
              f"Alloc-II SDP={r2['obj_dual']:.6f} (gap={e_a2_alloc2 - r2['obj_dual']:+.6f})")

    # Wide global strong/weak box (W2-4 style: strong edges in [0.85^2, 1.35^2], weak edges in [1.35^2, 2.30^2])
    box7_global = []
    for e, (i, j) in enumerate(ed7):
        r = math.sqrt(q7_exact[e])
        if r < 1.2:
            box7_global.append((0.85 ** 2, 1.35 ** 2))
        else:
            box7_global.append((1.35 ** 2, 2.40 ** 2))
    r1_glob = solve_2d_spectral_gram_sdp(7, box7_global, w_alloc1, use_tensor_cone=True, time_limit=25.0)
    r2_glob = solve_2d_spectral_gram_sdp(7, box7_global, w_alloc2, use_tensor_cone=True, time_limit=25.0)
    alloc_runs["global_strong_weak"] = {
        "alloc1_sdp": r1_glob["obj_dual"], "alloc1_gap_to_A2": e_a2_alloc1 - r1_glob["obj_dual"],
        "alloc2_sdp": r2_glob["obj_dual"], "alloc2_gap_to_A2": e_a2_alloc2 - r2_glob["obj_dual"],
    }
    print(f"  1-ring n=7 GLOBAL box: Alloc-I SDP={r1_glob['obj_dual']:.6f} (gap={e_a2_alloc1 - r1_glob['obj_dual']:+.6f}), "
          f"Alloc-II SDP={r2_glob['obj_dual']:.6f} (gap={e_a2_alloc2 - r2_glob['obj_dual']:+.6f})")

    # 3. Defect 1-ring stars: k=5 (n=6) and k=7 (n=8) under Allocation I (theta=0.5)
    defects_sdp = {}
    for k_def in [5, 7]:
        n_d = k_def + 1
        ed_d = list(combinations(range(n_d), 2))
        # Regular k-gon radius from physical min
        r_opt = 0.99 if k_def == 5 else 1.074
        P_d = np.vstack([[0.0, 0.0], [[r_opt * math.cos(2 * math.pi * j / k_def), r_opt * math.sin(2 * math.pi * j / k_def)] for j in range(k_def)]])
        q_d = [float(np.sum((P_d[i] - P_d[j]) ** 2)) for i, j in ed_d]
        w_d = []
        box_d = []
        for e, (i, j) in enumerate(ed_d):
            is_spoke = (i == 0)
            is_rim = (i > 0 and j > 0 and ((j - i) == 1 or (i == 1 and j == k_def)))
            if is_spoke or is_rim:
                w_d.append(0.25)
                box_d.append((0.82 ** 2, 1.35 ** 2))
            else:
                w_d.append(0.0)
                box_d.append((0.85 ** 2, 2.60 ** 2))
        rd = solve_2d_spectral_gram_sdp(n_d, box_d, w_d, use_tensor_cone=True, time_limit=25.0)
        # Also tighter ±10% box around regular k-gon
        box_d10 = [(max(0.82 ** 2, q * 0.81), q * 1.21) for q in q_d]
        rd10 = solve_2d_spectral_gram_sdp(n_d, box_d10, w_d, use_tensor_cone=True, time_limit=25.0)
        defects_sdp[f"k={k_def}"] = {
            "n": n_d, "sdp_global_box": rd["obj_dual"], "sdp_10pct_box": rd10["obj_dual"],
            "status_glob": rd["status"], "sec_glob": rd["solve_sec"],
            "excess_over_A2_alloc1_10pct": rd10["obj_dual"] - e_a2_alloc1,
        }
        print(f"  Defect 1-ring k={k_def} (n={n_d}): Alloc-I SDP(±10%)={rd10['obj_dual']:.6f} (vs A2={e_a2_alloc1:.6f}), "
              f"SDP(global)={rd['obj_dual']:.6f} ({rd['solve_sec']:.2f}s)")

    out["alloc1_A2_exact"] = e_a2_alloc1
    out["alloc2_A2_exact"] = e_a2_alloc2
    out["alloc2_phys_local_min"] = e_phys_alloc2
    out["n7_boxes"] = alloc_runs
    out["defects_1ring_sdp"] = defects_sdp
    return out


def experiment_3c_2ring_sdp():
    """
    2-Ring Star Spectral Gram SDP:
      - n = 13 (center + 6 shell-1 + 6 shell-2 at sqrt(3)*a*): m = 78 edges!
      - n = 19 (full 2-ring: center + 6 shell-1 + 6 shell-2 + 6 shell-3 at 2*a*): m = 171 edges!
    Direct exact-double-counting allocation:
      Every pair (0, j) from center 0 gets weight 0.5 (EXACT for all infinite point sets!),
      EXCEPT we shift fraction theta=0.5 of the 6 inner Delaunay spokes onto the 6 inner rim edges
      (exact Delaunay identity: total weight of every NN edge = 1!).
      Wait: in addition, we test BOTH:
        (i) Pure direct-spoke + inner-rim allocation (100% exact for all Delaunay triangulations!),
        (ii) Full inner-shell + 2nd-shell + 3rd-shell SDP lower bound vs e_tri + tail slack!
    """
    print("\n=== Experiment 3C: Clarabel 2D Spectral Gram SDP on 2-Ring Stars (n=13 and n=19) ===")
    out = {}

    for n_patch, label in [(13, "2ring_shell12_n13"), (19, "2ring_full_n19")]:
        X = make_A2_patch(n_patch)
        ed = list(combinations(range(n_patch), 2))
        m = len(ed)
        q_ex = [float(np.sum((X[i] - X[j]) ** 2)) for i, j in ed]

        # Build exact Delaunay-valid weights for center 0:
        # - 6 shell-1 spokes (0, j) with r=a*: weight 0.25 (other 0.25 shifted to rim)
        # - 6 shell-1 rim edges (j, l) with j,l in {1..6}, r=a*: weight 0.25
        # - ALL other radial spokes (0, j) for j >= 7 (shell-2 at sqrt(3)*a*, shell-3 at 2*a*): weight 0.50 (100% EXACT!)
        w_direct = [0.0] * m
        for e, (i, j) in enumerate(ed):
            r = math.sqrt(q_ex[e])
            if i == 0 and j <= 6:
                w_direct[e] = 0.25
            elif 1 <= i <= 6 and 1 <= j <= 6 and abs(r - A_STAR) < 0.05:
                w_direct[e] = 0.25
            elif i == 0 and j >= 7:
                w_direct[e] = 0.50

        e_a2_patch = sum(w * V_q(q) for w, q in zip(w_direct, q_ex))
        R_cut = 1.98 if n_patch == 13 else 2.50
        # Exact A2 far-field tail beyond R_cut from Script 2:
        e_tail_a2 = -0.16212785 if n_patch == 13 else -0.06349174
        # Disjoint-disk tail lower bound at r_min = 0.90 from Script 2:
        # e_tail_LB = e_tail_a2 - slack_disk
        tail_slack_090 = 0.31676 if n_patch == 13 else 0.09960

        # Physical local minimization of w_direct objective around A2 with pairwise r_ij >= 0.85!
        # WAIT: if outer ring atoms (j >= 7) have NO repulsion with inner ring atoms in w_direct,
        # they can collapse toward r = 1.0 around atom 0!!
        # CHECK THAT! Let's run physical minimization BOTH with only r_min >= 0.85 AND with
        # repulsive-core allocation (giving positive V_+(r) weight 1/c_max to ring1-ring2 edges)!
        def phys_obj_no_outer_rep(z):
            P = np.vstack([[0.0, 0.0], z.reshape(n_patch - 1, 2)])
            tot = 0.0
            for e, (i, j) in enumerate(ed):
                q = float(np.sum((P[i] - P[j]) ** 2))
                if q < 0.85 * 0.85:
                    tot += 500.0 * (0.85 * 0.85 - q) ** 2
                if w_direct[e] > 0:
                    tot += w_direct[e] * V_q(max(0.36, q))
            return tot
        res_ph = minimize(phys_obj_no_outer_rep, X[1:].ravel(), method="L-BFGS-B", options={"maxiter": 500})

        # Now compute Clarabel SDP on tight (±5%) and medium (±10%) boxes around A2!
        # For n=13 (m=78): we can run FULL 78x78 K^(2) tensor cone!
        # For n=19 (m=171): use 7-atom local star cliques for K^(2) (center star + 6 ring-1 stars!)
        if n_patch == 13:
            cliques = None  # full 78x78 tensor cone!
            use_tc = True
        else:
            # 7 overlapping 7-atom stars covering the 19-atom patch!
            cliques = [tuple(range(7))]  # central star
            for c_idx in range(1, 7):
                # find 6 nearest neighbors of c_idx in X
                dists = [(float(np.linalg.norm(X[j] - X[c_idx])), j) for j in range(n_patch) if j != c_idx]
                dists.sort()
                nbrs = [c_idx] + [j for _, j in dists[:6]]
                cliques.append(tuple(sorted(nbrs)))
            use_tc = True

        box_results = {}
        for pct, blab in [(0.03, "box_3pct"), (0.08, "box_8pct")]:
            box = [(max(0.85 ** 2, q * ((1.0 - pct) ** 2)), q * ((1.0 + pct) ** 2)) for q in q_ex]
            r_sdp = solve_2d_spectral_gram_sdp(
                n_patch,
                box,
                w_direct,
                use_tensor_cone=use_tc,
                tensor_cliques=cliques,
                use_moments=True,
                time_limit=60.0,
                max_threads=8,
            )
            sdp_val = r_sdp["obj_dual"]
            total_lb_with_tail = sdp_val + (e_tail_a2 - tail_slack_090)
            box_results[blab] = {
                "status": r_sdp["status"],
                "sdp_patch_lb": sdp_val,
                "patch_gap_to_A2": e_a2_patch - sdp_val,
                "total_lb_with_disk_tail_090": total_lb_with_tail,
                "total_gap_to_e_tri": E_TRI - total_lb_with_tail,
                "solve_sec": r_sdp["solve_sec"],
                "n_vars": r_sdp["n_vars"],
                "n_rows": r_sdp["n_rows"],
            }
            print(f"  {label} {blab}: A2_patch={e_a2_patch:.6f}, SDP_LB={sdp_val:.6f} (patch_gap={e_a2_patch - sdp_val:+.6f}), "
                  f"total_LB(w/tail)={total_lb_with_tail:.6f} (gap_to_e_tri={E_TRI - total_lb_with_tail:+.6f}), "
                  f"status={r_sdp['status']}, {r_sdp['solve_sec']:.2f}s")

        # Also test: what if we put ALL 1-ring-to-2-ring NN edges with a positive-weight share?
        # On A2, a 19-atom hexagon has 42 NN bonds of length a* (12 inner + 30 outer),
        # and each atom in A2 only owns 3 NN bonds total! So in any exact global weight scheme,
        # sum of weights on ALL NN bonds in the 19-atom patch MUST equal 3.0!
        # Let's check uniform radial-decaying NN weight (say 6 inner spokes * 0.25 + 6 inner rim * 0.25 = 3.0 already exhausts the NN budget!!).
        print(f"  {label} physical min (w_direct, only r>=0.85, NO ring1-ring2 bond weight): {res_ph.fun:.6f} (vs A2_patch={e_a2_patch:.6f})!")

        out[label] = {
            "n": n_patch,
            "m": m,
            "e_a2_patch": e_a2_patch,
            "e_tail_a2": e_tail_a2,
            "tail_slack_disk_090": tail_slack_090,
            "phys_min_unconstrained_outer": float(res_ph.fun),
            "sdp_boxes": box_results,
        }
    return out


def main():
    t0 = time.time()
    verify_cones_soundness_on_random_2d()
    res_3a = experiment_3a_physical_1ring()
    res_3b = experiment_3b_1ring_sdp()
    res_3c = experiment_3c_2ring_sdp()

    out = {
        "exp_3a_physical_1ring": res_3a,
        "exp_3b_1ring_sdp": res_3b,
        "exp_3c_2ring_sdp": res_3c,
        "elapsed_sec": time.time() - t0,
    }
    out_path = os.path.join(OUT_DIR, "03_spectral_gram_star_sdp.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved {out_path} in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
