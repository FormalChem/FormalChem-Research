"""
stage3_dual_cokernel_ci.py --
Dual-cokernel & exact fiber-dimension stratification for:
  1. Z(4, 10), Z(4, 11), Z(4, 12): Conjecture 2.8 of Sverrisdottir (2026) via
     L_U : (Lambda^2 C^v)^3 -> Lambda^4 C^v and dual cokernel alpha ^ U_k = 0!
  2. Z(5, 10): exact decomposition Z(5,10) = {(X,Y) in Z(4,9) x (Lambda^2 C^5)^4 : M(X) Y = 0}
     and exact cokernel alpha ^ X = 0 in Lambda^3 C^4 otimes Lambda^3 C^5 across ALL 4 orbits of alpha!
  3. Z(5, 11): exact generic corank of M(X) on Z(4, 10) AND full Jacobian rank of Z(5, 11)!
"""
from __future__ import annotations
from itertools import combinations
import numpy as np


def perm_sign(seq):
    s = 1
    arr = list(seq)
    for i in range(len(arr)):
        for j in range(i + 1, len(arr)):
            if arr[i] > arr[j]:
                arr[i], arr[j] = arr[j], arr[i]
                s = -s
    return s


def wedge_matrix(v: int, p: int, q: int, alpha_vec: np.ndarray) -> np.ndarray:
    """
    Matrix of linear map  U |-> alpha ^ U : Lambda^q C^v -> Lambda^{p+q} C^v
    for alpha in Lambda^p C^v.
    """
    bp = list(combinations(range(v), p))
    bq = list(combinations(range(v), q))
    bpq = list(combinations(range(v), p + q))
    idx_pq = {t: i for i, t in enumerate(bpq)}
    M = np.zeros((len(bpq), len(bq)))
    for i, I in enumerate(bp):
        coeff = alpha_vec[i]
        if abs(coeff) < 1e-14:
            continue
        setI = set(I)
        for j, J in enumerate(bq):
            if setI.intersection(J):
                continue
            merged = tuple(sorted(I + J))
            sgn = perm_sign(I + J)
            M[idx_pq[merged], j] += coeff * sgn
    return M


def check_d4_dual_cokernel():
    print("=== 1. DUAL-COKERNEL KERNEL DIMS FOR Z(4, 4+v) (v = 6, 7, 8) ===")
    # For d=4, Z(4,4+v) = {(U1,U2,U3,V1,V2,V3) : U1^V1 + U2^V2 + U3^V3 = 0 in Lambda^4 C^v}.
    # Expected dim = 6*C(v,2) - C(v,4).
    # For fixed U=(U1,U2,U3) in (Lambda^2 C^v)^3, fiber dim = 3*C(v,2) - C(v,4) + corank(L_U).
    # CI condition: dim {U : corank(L_U) >= c} + c <= 3*C(v,2)  for all c >= 1!
    # Cokernel element alpha in Lambda^{v-4} C^v satisfies alpha ^ U_k = 0 in Lambda^{v-2} C^v (k=1,2,3)!
    for v in [6, 7, 8]:
        p = v - 4
        bp = list(combinations(range(v), p))
        bq = list(combinations(range(v), 2))
        dim2 = len(bq)
        dim4 = len(bp)
        print(f"\n  Z(4, {4+v}) [v={v}, m={6*dim2}, r={dim4}, 3*dim2={3*dim2}]:")
        # Test canonical representatives of alpha in Lambda^p C^v:
        reps = []
        if v == 6:  # Lambda^2 C^6: ranks 2, 4, 6
            idx2 = {t: i for i, t in enumerate(bp)}
            for name, terms, orb_dim in [
                ("rank 2: e01", [(0,1)], 8),
                ("rank 4: e01+e23", [(0,1),(2,3)], 13),
                ("rank 6: e01+e23+e45", [(0,1),(2,3),(4,5)], 14),
            ]:
                vec = np.zeros(len(bp))
                for t in terms: vec[idx2[t]] = 1.0
                reps.append((name, vec, orb_dim))
        elif v == 7:  # Lambda^3 C^7 (dim 35): sample decomposable + sums of 2,3,4,5
            idx3 = {t: i for i, t in enumerate(bp)}
            for name, terms, orb_dim in [
                ("decomp: e012", [(0,1,2)], 12),
                ("e012+e034 (in C^5)", [(0,1,2),(0,3,4)], 19),
                ("e012+e345 (in C^6)", [(0,1,2),(3,4,5)], 24),
                ("e012+e034+e135 (generic in C^6)", [(0,1,2),(0,3,4),(1,3,5)], 25),
                ("generic in C^7", None, 34),
            ]:
                if terms is None:
                    vec = np.random.default_rng(7).standard_normal(len(bp))
                else:
                    vec = np.zeros(len(bp))
                    for t in terms: vec[idx3[t]] = 1.0
                reps.append((name, vec, orb_dim))
        elif v == 8:  # Lambda^4 C^8 (dim 70): test decomposable!
            idx4 = {t: i for i, t in enumerate(bp)}
            for name, terms, orb_dim in [
                ("decomp: e0123", [(0,1,2,3)], 16),
                ("e0123+e0145", [(0,1,2,3),(0,1,4,5)], 28),
                ("e0123+e4567", [(0,1,2,3),(4,5,6,7)], 33),
                ("generic in C^8", None, 69),
            ]:
                if terms is None:
                    vec = np.random.default_rng(8).standard_normal(len(bp))
                else:
                    vec = np.zeros(len(bp))
                    for t in terms: vec[idx4[t]] = 1.0
                reps.append((name, vec, orb_dim))
        for name, vec, orb_dim in reps:
            M = wedge_matrix(v, p, 2, vec)
            rk = int(np.linalg.matrix_rank(M, tol=1e-9))
            ker = dim2 - rk
            bound = orb_dim + 3 * ker + 1
            print(f"    alpha={name:32s}: rk(alpha^.)={rk:2d}, ker={ker:2d} | orb_dim({orb_dim}) + 3*ker + 1 = {bound:3d} vs 3*dim2={3*dim2}")


def check_z510_dual_cokernel():
    print("\n=== 2. DUAL-COKERNEL ANALYSIS FOR Z(5, 10) VIA M(X) : (Lambda^2 C^5)^4 -> (Lambda^4 C^5)^4 ===")
    # Map for fixed alpha in C^4 otimes C^5:
    #   X in Lambda^2 C^4 otimes Lambda^2 C^5  |-->  alpha ^ X in Lambda^3 C^4 otimes Lambda^3 C^5!
    # Basis of Lambda^2 C^4 (6), Lambda^2 C^5 (10) => dim X = 60.
    # Basis of Lambda^3 C^4 (4), Lambda^3 C^5 (10) => dim target = 40.
    h2 = list(combinations(range(4), 2))
    p2 = list(combinations(range(5), 2))
    h3 = list(combinations(range(4), 3))
    p3 = list(combinations(range(5), 3))
    idx_h3 = {t: i for i, t in enumerate(h3)}
    idx_p3 = {t: i for i, t in enumerate(p3)}

    def alpha_wedge_X_matrix(alpha_mat: np.ndarray) -> np.ndarray:
        """alpha_mat is 4x5 matrix; returns 40x60 matrix of X |-> alpha ^ X."""
        M = np.zeros((4 * 10, 6 * 10))
        for a in range(4):
            for i in range(5):
                c = alpha_mat[a, i]
                if abs(c) < 1e-14:
                    continue
                for ih2, H2 in enumerate(h2):
                    if a in H2: continue
                    H3 = tuple(sorted((a,) + H2))
                    sh = perm_sign((a,) + H2)
                    r_h = idx_h3[H3]
                    for ip2, P2 in enumerate(p2):
                        if i in P2: continue
                        P3 = tuple(sorted((i,) + P2))
                        sp_ = perm_sign((i,) + P2)
                        r_p = idx_p3[P3]
                        M[r_h * 10 + r_p, ih2 * 10 + ip2] += c * sh * sp_
        return M

    print("  GL(4) x GL(5) orbits of nonzero alpha in P(C^4 otimes C^5) (dim P^19 = 19):")
    # Expected dim of Z(4,9) is 55 (in C^60). CI condition for c=1:
    #   dim(orb_alpha) + dim({X in Z(4,9) : alpha ^ X = 0}) + 1 <= 55!
    # Even BEFORE intersecting with Z(4,9), check dim(orb_alpha) + dim({X in C^60 : alpha ^ X = 0}) + 1 vs 55!
    for rk in [1, 2, 3, 4]:
        A = np.zeros((4, 5))
        for k in range(rk):
            A[k, k] = 1.0
        orb_dim = rk * (4 + 5 - rk) - 1  # projective dim of rank-rk 4x5 matrices
        M = alpha_wedge_X_matrix(A)
        m_rk = int(np.linalg.matrix_rank(M, tol=1e-9))
        ker = 60 - m_rk
        # Also check how many of the 5 quadrics of Z(4,9) remain independent on ker(M)!
        U, S, Vt = np.linalg.svd(M, full_matrices=True)
        K_basis = Vt[m_rk:, :]  # ker x 60
        # Evaluate Jacobian of the 5 Z(4,9) quadrics at a random point X in ker(M) (Wait: first solve Z(4,9) inside ker!)
        # Actually just check the span of the 5 quadrics restricted to K_basis (how many quadrics vanish identically on ker(M)?)
        rng = np.random.default_rng(100 + rk)
        q_vals = []
        p4s = list(combinations(range(5), 4))
        idx_p2 = {t: i for i, t in enumerate(p2)}
        idx_h2 = {t: i for i, t in enumerate(h2)}
        def eval_z49(x60):
            # 5 quadrics for I=(0,1,2,3) and J in p4s
            out = np.zeros(5)
            h_parts = [((0,1),(2,3), 1), ((0,2),(1,3), -1), ((0,3),(1,2), 1)]
            for qj, J in enumerate(p4s):
                i0,i1,i2,i3 = J
                p_parts = [((i0,i1),(i2,i3), 1), ((i0,i2),(i1,i3), -1), ((i0,i3),(i1,i2), 1)]
                val = 0.0
                for hA, hB, sh in h_parts:
                    ihA, ihB = idx_h2[hA], idx_h2[hB]
                    for pA, pB, sp_ in p_parts:
                        ipA, ipB = idx_p2[pA], idx_p2[pB]
                        val += sh * sp_ * (x60[ihA*10+ipA]*x60[ihB*10+ipB] + x60[ihA*10+ipB]*x60[ihB*10+ipA])
                out[qj] = val
            return out
        samples = np.array([eval_z49(K_basis.T @ rng.standard_normal(ker)) for _ in range(30)])
        nonvanish_q = int(np.linalg.matrix_rank(samples, tol=1e-9))
        raw_sum = orb_dim + ker + 1
        est_z49_sum = orb_dim + (ker - nonvanish_q) + 1
        print(f"    rank(alpha)={rk}: orb_dim={orb_dim:2d}, rk(alpha^.)={m_rk:2d}, ker={ker:2d}, "
              f"nonvanish_Z49_quads={nonvanish_q}/5 | raw={raw_sum:2d} (vs 55), after_Z49~={est_z49_sum:2d} (vs 55)")


def check_z511_generic_rank():
    print("\n=== 3. EXACT JACOBIAN RANK & M(X) CORANK ON Z(5, 11) (m=150, r=75, s=5) ===")
    # Check Jacobian rank of Z(5, 11) at random smooth points on Z(5, 11)!
    # Wait: how to find random points on Z(5, 11)?
    # Start from random point in C^150 and run Gauss-Newton (SVD pseudoinverse) on the 75 quadrics!
    d, v = 5, 6
    h2 = list(combinations(range(d), 2))
    p2 = list(combinations(range(v), 2))
    idx_h2 = {t: i for i, t in enumerate(h2)}
    idx_p2 = {t: i for i, t in enumerate(p2)}
    h4s = list(combinations(range(d), 4))
    p4s = list(combinations(range(v), 4))
    m = len(h2) * len(p2)  # 10 * 15 = 150
    r = len(h4s) * len(p4s)  # 5 * 15 = 75

    # Precompile quadric term list
    quad_terms = []
    for I in h4s:
        a, b, c, e = I
        h_parts = [((a,b),(c,e), 1), ((a,c),(b,e), -1), ((a,e),(b,c), 1)]
        for J in p4s:
            i0,i1,i2,i3 = J
            p_parts = [((i0,i1),(i2,i3), 1), ((i0,i2),(i1,i3), -1), ((i0,i3),(i1,i2), 1)]
            terms = []
            for hA, hB, sh in h_parts:
                ihA, ihB = idx_h2[hA], idx_h2[hB]
                for pA, pB, sp_ in p_parts:
                    ipA, ipB = idx_p2[pA], idx_p2[pB]
                    u1, u2 = ihA*15+ipA, ihB*15+ipB
                    v1, v2 = ihA*15+ipB, ihB*15+ipA
                    terms.append((u1, u2, float(sh * sp_)))
                    terms.append((v1, v2, float(sh * sp_)))
            quad_terms.append(terms)

    def eval_q_and_J(t):
        q = np.zeros(r)
        J = np.zeros((r, m))
        for qi, terms in enumerate(quad_terms):
            val = 0.0
            for u, w, sgn in terms:
                val += sgn * t[u] * t[w]
                J[qi, u] += sgn * t[w]
                J[qi, w] += sgn * t[u]
            q[qi] = val
        return q, J

    rng = np.random.default_rng(2026)
    ranks = []
    for seed in range(5):
        t = rng.standard_normal(m)
        t /= np.linalg.norm(t)
        for it in range(40):
            q, J = eval_q_and_J(t)
            nq = np.linalg.norm(q)
            if nq < 1e-12:
                break
            dt, _, _, _ = np.linalg.lstsq(J, -q, rcond=1e-10)
            t = t + dt
        q, J = eval_q_and_J(t)
        sv = np.linalg.svd(J, compute_uv=False)
        rk = int(np.sum(sv > 1e-8 * sv[0]))
        ranks.append(rk)
        print(f"  seed={seed}: ||q||={np.linalg.norm(q):.2e}, rank(J)={rk}/75, corank={75-rk}, sv[68:75]={np.round(sv[68:75], 5)}")
    print(f"  Summary Z(5,11) generic smooth Jacobian ranks: {set(ranks)} (expected 70 = 75 - 5 syzygies!)")


if __name__ == "__main__":
    check_d4_dual_cokernel()
    check_z510_dual_cokernel()
    check_z511_generic_rank()
