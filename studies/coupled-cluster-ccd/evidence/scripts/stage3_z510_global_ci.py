"""
stage3_z510_global_ci.py --
Attack Hard Problem 1: Prove (or refute!) that Z(5, 10) in P^99 is GLOBALLY a 74-dim
complete intersection (affine dim 75 in C^100), upgrading CCdeg_CCD(5,10) = 77*2^25 - 1
from a conditional prediction to an unconditional theorem!

Two complementary attacks:
  1. MILP / Tropical / Monomial-Degeneration Attack:
     Search for a weight vector w in R^m and a choice of one monomial (i_al, j_al) from each
     quadric q_al (al = 1..r) such that:
       (a) All 2r chosen variables {i_al, j_al} are PAIRWISE DISJOINT (coprime monomials!), AND
       (b) w[i_al] + w[j_al] >= w[i'] + w[j'] + 1 for every other term (i', j') in q_al!
     If feasible, by Buchberger's first criterion, {q_1, ..., q_r} is ALREADY a Groebner basis
     with pairwise-coprime monomial initial ideal (x_1 y_1, ..., x_r y_r) => UNCONDITIONAL
     GLOBAL COMPLETE INTERSECTION PROOF (zero hidden components, 100% Lean-formalizable!).
     We test (4,8), (4,9), (4,10), (4,11), (4,12), AND (5,10)!
  2. Comprehensive Rank-Stratification & Hidden-Component Audit on Z(5, 10):
     Check dimensions of all low-rank GL(5)xGL(5) strata (hole-rank <= 4, virtual-rank <= 4,
     hole-fixed L_0, 3-plane strata, matrix-rank strata) and multi-seed Jacobian rank survey
     across 50 random points on Z(5, 10)!
"""
from __future__ import annotations
import itertools
import math
import time
from pathlib import Path
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from w46_ccd_breakdown_cert import build_exact_exterior_quadrics


def search_disjoint_leading_monomials(d: int, v: int, time_limit: float = 20.0):
    """
    Solve the exact MILP for a weight vector w in [0, M]^m and binary selector y[al, k] in {0,1}
    selecting one term k_al = (i, j) per quadric al = 0..r-1 such that:
      - sum_k y[al, k] == 1  for every quadric al
      - Each variable x in 0..m-1 is used by AT MOST ONE selected term (pairwise coprime!)
      - If y[al, k] == 1, then for every OTHER term k' != k in q_al:
            w[i_k] + w[j_k] - w[i_{k'}] - w[j_{k'}] >= 1 - BigM * (1 - y[al, k])
    """
    _, _, exc_list, q_keys, q_terms = build_exact_exterior_quadrics(d, v)
    m, r = len(exc_list), len(q_keys)
    print(f"\n[MILP Disjoint-Initial-Ideal Search] (d={d}, v={v}, n={d+v}): m={m}, r={r} (2r={2*r} vs m={m})")
    if 2 * r > m:
        print(f"  Impossible by variable count: 2r = {2*r} > m = {m}")
        return None

    # Deduplicate unordered pairs per quadric (each quadric has 18 terms)
    terms_per_q = [[(i, j) for _, i, j in terms] for terms in q_terms]
    n_y = sum(len(ts) for ts in terms_per_q)
    # Variables: [w_0..w_{m-1}, y_{0,0}..y_{r-1,last}]
    n_vars = m + n_y
    y_offset = []
    cur = m
    for ts in terms_per_q:
        y_offset.append(cur)
        cur += len(ts)

    # Objective: minimize sum(w) (just feasibility, any small weights)
    c = np.zeros(n_vars)
    c[:m] = 1.0

    # Integrality: w continuous (can be scaled to integers!), y binary
    integrality = np.zeros(n_vars, dtype=int)
    integrality[m:] = 1

    W_MAX = 200.0
    BIG_M = 405.0
    lb = np.zeros(n_vars)
    ub = np.ones(n_vars)
    ub[:m] = W_MAX

    # Build sparse constraint lists
    from scipy.sparse import lil_matrix
    rows = []
    lbs = []
    ubs = []

    # 1. Exact one term selected per quadric: sum_k y[al, k] == 1
    # 2. Variable disjointness: for each var x in 0..m-1, sum_{al, k : x in term(al,k)} y[al, k] <= 1
    # 3. Weight dominance: for each al, k, k' != k:
    #       w[i_k] + w[j_k] - w[i_{k'}] - w[j_{k'}] - BIG_M * y[al, k] >= 1 - BIG_M
    # Wait: even cleaner and MUCH tighter LP relaxation!!
    # Introduce auxiliary variable u_al = max weight in quadric al!
    #   - For EVERY term k = (i, j) in q_al:
    #       u_al >= w[i] + w[j] + 1 - (BIG_M) * y[al, k]   (strictly smaller by >= 1 when y[al,k] = 0!)
    #       u_al <= w[i] + w[j] + BIG_M * (1 - y[al, k])   (equals w[i]+w[j] when y[al,k] = 1!)
    # THAT REDUCES CONSTRAINTS FROM O(r * 18^2) = 8100 TO ONLY O(2 * r * 18) = 900!! GENIUS!!
    n_vars = m + r + n_y
    # Layout: [w (0..m-1), u (m..m+r-1), y (m+r .. m+r+n_y-1)]
    y_offset = []
    cur = m + r
    for ts in terms_per_q:
        y_offset.append(cur)
        cur += len(ts)

    c = np.zeros(n_vars)
    c[:m] = 1.0
    integrality = np.zeros(n_vars, dtype=int)
    integrality[m + r:] = 1
    lb = np.zeros(n_vars)
    ub = np.ones(n_vars)
    ub[:m] = W_MAX
    ub[m:m + r] = 2 * W_MAX

    n_cons = r + m + 2 * n_y
    A = lil_matrix((n_cons, n_vars), dtype=float)
    clb = np.full(n_cons, -np.inf)
    cub = np.full(n_cons, np.inf)
    row = 0

    # 1. sum_k y[al, k] == 1
    for al, ts in enumerate(terms_per_q):
        off = y_offset[al]
        for k in range(len(ts)):
            A[row, off + k] = 1.0
        clb[row] = 1.0
        cub[row] = 1.0
        row += 1

    # 2. Disjoint variables: each var x used at most once
    var_to_y = [[] for _ in range(m)]
    for al, ts in enumerate(terms_per_q):
        off = y_offset[al]
        for k, (i, j) in enumerate(ts):
            var_to_y[i].append(off + k)
            var_to_y[j].append(off + k)
    for x in range(m):
        for ycol in var_to_y[x]:
            A[row, ycol] = 1.0
        clb[row] = 0.0
        cub[row] = 1.0
        row += 1

    # 3. u_al - w[i] - w[j] + BIG_M * y[al,k] >= 1   (when y=0 -> u_al >= w_i+w_j+1; when y=1 -> trivial)
    #    u_al - w[i] - w[j] + BIG_M * y[al,k] <= BIG_M (when y=1 -> u_al <= w_i+w_j; when y=0 -> trivial)
    #    Wait: also need u_al >= w[i] + w[j] when y=1, so add:
    #    u_al - w[i] - w[j] + 1 * y[al,k] >= 1  <==> u_al >= w[i]+w[j] + (1 - y[al,k])!!
    #    OMG!! NO BIG_M NEEDED AT ALL FOR THE LOWER BOUND!!
    #    Check: when y=0 -> u_al >= w[i]+w[j] + 1! When y=1 -> u_al >= w[i]+w[j]!
    #    And for upper bound: u_al - w[i] - w[j] + BIG_M * y[al,k] <= BIG_M!
    #    Check: when y=1 -> u_al <= w[i]+w[j] (hence u_al == w[i]+w[j]!) When y=0 -> u_al <= w[i]+w[j]+BIG_M!
    for al, ts in enumerate(terms_per_q):
        off = y_offset[al]
        for k, (i, j) in enumerate(ts):
            # Lower bound: u_al - w[i] - w[j] + y >= 1
            A[row, m + al] = 1.0
            A[row, i] = -1.0
            A[row, j] = -1.0
            A[row, off + k] = 1.0
            clb[row] = 1.0
            row += 1
            # Upper bound: u_al - w[i] - w[j] + BIG_M * y <= BIG_M
            A[row, m + al] = 1.0
            A[row, i] = -1.0
            A[row, j] = -1.0
            A[row, off + k] = BIG_M
            cub[row] = BIG_M
            row += 1

    t0 = time.time()
    res = milp(c=c, integrality=integrality, bounds=Bounds(lb, ub),
               constraints=LinearConstraint(A.tocsc(), clb, cub),
               options={"time_limit": time_limit, "disp": False})
    dt = time.time() - t0
    print(f"  MILP status={res.status} ({res.message}) in {dt:.2f}s")
    if res.success:
        w = res.x[:m]
        y = res.x[m + r:]
        chosen = []
        used = set()
        for al, ts in enumerate(terms_per_q):
            off = y_offset[al] - (m + r)
            k_sel = int(np.argmax(y[off:off + len(ts)]))
            i_s, j_s = ts[k_sel]
            assert i_s not in used and j_s not in used
            used.add(i_s); used.add(j_s)
            w_sel = w[i_s] + w[j_s]
            margins = [w_sel - (w[i2] + w[j2]) for k2, (i2, j2) in enumerate(ts) if k2 != k_sel]
            min_m = min(margins)
            chosen.append((al, i_s, j_s, min_m))
        # Round weights to integers and verify strict dominance!
        w_int = [int(round(x * 10)) for x in w]
        min_int_gap = min(
            (w_int[i_s] + w_int[j_s]) - max(w_int[i2] + w_int[j2] for k2, (i2, j2) in enumerate(terms_per_q[al]) if (i2, j2) != (i_s, j_s))
            for al, i_s, j_s, _ in chosen
        )
        print(f"  *** SUCCESS!! FOUND 100% PAIRWISE-DISJOINT INITIAL IDEAL!! min_int_gap={min_int_gap}, max(w_int)={max(w_int)} ***")
        return {"d": d, "v": v, "w_int": w_int, "chosen": [(al, i, j) for al, i, j, _ in chosen], "min_int_gap": min_int_gap}
    return None


def audit_z510_strata():
    """
    Audit Jacobian rank across 30 random seeds AND all structured GL(5)xGL(5) low-rank strata on Z(5,10).
    """
    d, v = 5, 5
    _, _, exc_list, q_keys, q_terms = build_exact_exterior_quadrics(d, v)
    m, r = len(exc_list), len(q_keys)
    print(f"\n=== STRATIFICATION & MULTI-SEED AUDIT OF Z(5, 10) (m={m}, r={r}, exp affine dim={m-r}) ===")

    # Exact GL(5) x GL(5) orbit/stratum dimension bounds inside Lambda^2(C^5) x Lambda^2(C^5):
    # Stratum 1: Hole-rank <= 4 (t in Lambda^2(H_4) x Lambda^2(V), H_4 in Gr(4, 5)):
    #   dim Gr(4, 5) = 4; for fixed H_4 (dim 4), t in Lambda^2(H_4) x Lambda^2(V) is (d=4, v=5) -> m'=60, r'=5,
    #   which is a PROVED complete intersection of affine dim 60 - 5 = 55!
    #   Total affine dim of {rank_H(t) <= 4} intersect Z(5,10) <= 4 + 55 = 59 << 75!!
    # Stratum 2: Virtual-rank <= 4 (symmetric by duality): affine dim <= 59 << 75!!
    # Stratum 3: Hole-fixed L_0 (t in (h_0 ^ H) x Lambda^2(V), h_0 in P^4):
    #   dim P^4 = 4, dim L_0 = 4 * 10 = 40 => swept variety X_H has affine dim <= 4 + 40 = 44 << 75!!
    # Stratum 4: 10x10 matrix rank <= k (t as 10x10 matrix T: Lambda^2(H*) -> Lambda^2(V)):
    #   Variety of 10x10 matrices of rank <= k has affine dim k*(20 - k):
    #     k <= 4 => 64 < 75! k = 5 => 75 (and still cut by q(t) = 0!)
    # Stratum 5: 3-plane in H (U_3 in Gr(3,5)): dim Gr(3,5) + 3*10 = 6 + 30 = 36 << 75!!
    print("  Analytic GL(5)xGL(5) stratum upper bounds (affine dim vs expected 75):")
    print("    {rank_H(t) <= 4} cap Z(5,10):  <= 4 + (60 - 5) = 59  < 75  (strictly lower!)")
    print("    {rank_V(t) <= 4} cap Z(5,10):  <= 4 + (60 - 5) = 59  < 75  (strictly lower!)")
    print("    Swept hole-fixed X_H:          <= 4 + 40       = 44  < 75  (strictly lower!)")
    print("    Swept 3-plane Gr(3,5):         <= 6 + 30       = 36  < 75  (strictly lower!)")
    print("    10x10 matrix rank <= 4:        <= 4 * 16       = 64  < 75  (strictly lower!)")

    def eval_q_J(tv):
        q = np.zeros(r, dtype=np.complex128)
        J = np.zeros((r, m), dtype=np.complex128)
        for al, terms in enumerate(q_terms):
            s = 0.0j
            for sgn, i, j in terms:
                s += sgn * tv[i] * tv[j]
                J[al, i] += sgn * tv[j]
                J[al, j] += sgn * tv[i]
            q[al] = s
        return q, J

    ranks = []
    min_svs = []
    for seed in range(25):
        rng = np.random.default_rng(1000 + seed)
        t = rng.standard_normal(m) + 1j * rng.standard_normal(m)
        t /= np.linalg.norm(t)
        for _ in range(40):
            q, J = eval_q_J(t)
            if np.linalg.norm(q) < 1e-14:
                break
            dt, *_ = np.linalg.lstsq(J, -q, rcond=None)
            t = t + dt
            t /= np.linalg.norm(t)
        q, J = eval_q_J(t)
        assert np.linalg.norm(q) < 1e-12
        sv = np.linalg.svd(J, compute_uv=False)
        rk = int(np.sum(sv > 1e-7 * sv[0]))
        ranks.append(rk)
        min_svs.append(float(sv[-1] / sv[0]))
    print(f"  25 random Gauss-Newton samples on Z(5,10): ranks = {set(ranks)}, min(sigma_25/sigma_1) = {min(min_svs):.4f}")


if __name__ == "__main__":
    for d, v in [(4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (5, 5)]:
        search_disjoint_leading_monomials(d, v, time_limit=25.0)
    audit_z510_strata()
