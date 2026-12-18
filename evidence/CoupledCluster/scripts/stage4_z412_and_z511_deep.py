"""
stage4_z412_and_z511_deep.py --
Stage 4 Task A:
  1. Attack Z(4, 12) (v = 8, m = 168, r = 70): the LAST remaining case of the entire
     infinite family Z(4, n) (n >= 8)!
     - Check smooth points on Z(4, 12) (does J have full rank 70/70?).
     - Test Antonyan's e_7 Cartan subspace c subset Lambda^4 C^8 (7 basis 4-forms),
       decomposable/nilpotent orbits, and adversarial optimization of ker(alpha ^ .)
       vs orbit dim in P(Lambda^4 C^8) (target bound: pdim + 3*ker + 1 <= 83 < 84!).
  2. Deep structural anatomy of Z_full(5, 11):
     - Inspect rank of the 10x15 matrix T(t) : Lambda^2 C^5 -> Lambda^2 C^6,
       symmetries, and exact codimension-1 equation on X in Z(4, 10) where corank M(X) jumps 4 -> 6!
     - Check whether Z_full(5, 11) is irreducible and what its degree / excess structure is!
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
    bp = list(combinations(range(v), p))
    bq = list(combinations(range(v), q))
    bpq = list(combinations(range(v), p + q))
    idx_pq = {t: i for i, t in enumerate(bpq)}
    M = np.zeros((len(bpq), len(bq)))
    for i, I in enumerate(bp):
        coeff = alpha_vec[i]
        if abs(coeff) < 1e-14: continue
        setI = set(I)
        for j, J in enumerate(bq):
            if setI.intersection(J): continue
            merged = tuple(sorted(I + J))
            M[idx_pq[merged], j] += coeff * perm_sign(I + J)
    return M


def gl_orbit_pdim(v: int, p: int, alpha_vec: np.ndarray) -> int:
    bp = list(combinations(range(v), p))
    idx = {t: i for i, t in enumerate(bp)}
    cols = []
    for a in range(v):
        for b in range(v):
            out = np.zeros(len(bp))
            for k, tup in enumerate(bp):
                val = alpha_vec[k]
                if abs(val) < 1e-14: continue
                for pos, x in enumerate(tup):
                    if x == b:
                        lst = list(tup)
                        lst[pos] = a
                        if len(set(lst)) < p: continue
                        out[idx[tuple(sorted(lst))]] += val * perm_sign(lst)
            cols.append(out)
    return int(np.linalg.matrix_rank(np.column_stack(cols), tol=1e-9)) - 1


def attack_z412():
    print("=== 1. ATTACKING Z(4, 12) (v=8, m=168, r=70, 3*dim2=84) ===")
    v = 8
    b4 = list(combinations(range(v), 4))
    idx4 = {t: i for i, t in enumerate(b4)}

    def make4(terms):
        vec = np.zeros(70)
        for item in terms:
            if len(item) == 2 and isinstance(item[0], tuple):
                t, c = item
            else:
                t, c = item, 1.0
            vec[idx4[tuple(sorted(t))]] += c
        return vec

    # Standard Antonyan (1981) Cartan subspace c subset Lambda^4 C^8 (dim 7):
    # p1 = 0123 + 4567, p2 = 0145 + 2367, p3 = 0167 + 2345,
    # p4 = 0246 + 1357, p5 = 0257 + 1346, p6 = 0347 + 1256, p7 = 0356 + 1247
    cartan_basis = [
        [(0,1,2,3),(4,5,6,7)],
        [(0,1,4,5),(2,3,6,7)],
        [(0,1,6,7),(2,3,4,5)],
        [(0,2,4,6),(1,3,5,7)],
        [(0,2,5,7),(1,3,4,6)],
        [(0,3,4,7),(1,2,5,6)],
        [(0,3,5,6),(1,2,4,7)],
    ]
    P_basis = [make4(t) for t in cartan_basis]

    # Also test key sub-space / nilpotent / low-support orbits in Lambda^4 C^8!
    # CRITICAL CHECK: what about alpha = e_0 ^ beta where beta in Lambda^3 C^7 (ALL 9 Schouten orbits of C^7!!)?
    # Wait: if alpha = e_0 ^ beta (divisible by a vector e_0), then alpha ^ U = 0 iff beta ^ (U mod e_0) = 0!!
    # Let's compute EVERY ONE of the 9 orbits e_0 ^ O_i (i=1..9) PLUS Cartan combinations PLUS mixed/nilpotent forms!
    schouten7 = [
        ("e0 ^ O1 (0123)",                     [(0,1,2,3)]),
        ("e0 ^ O2 (0123+0145)",                [(0,1,2,3),(0,1,4,5)]),
        ("e0 ^ O3 (0123+0145+0167)",           [(0,1,2,3),(0,1,4,5),(0,1,6,7)]),
        ("e0 ^ O4 (0124+0135+0236)",           [(0,1,2,4),(0,1,3,5),(0,2,3,6)]),
        ("e0 ^ O5 (0123+0456)",                [(0,1,2,3),(0,4,5,6)]),
        ("e0 ^ O6 (0124+0135+0236+0167)",      [(0,1,2,4),(0,1,3,5),(0,2,3,6),(0,1,6,7)]),
        ("e0 ^ O7 (0123+0456+0147)",           [(0,1,2,3),(0,4,5,6),(0,1,4,7)]),
        ("e0 ^ O8 (0123+0456+0147+0257)",      [(0,1,2,3),(0,4,5,6),(0,1,4,7),(0,2,5,7)]),
        ("e0 ^ O9 (generic in e0^Lambda^3)",   [(0,1,2,3),(0,4,5,6),(0,1,4,7),(0,2,5,7),(0,3,6,7)]),
        # Duals (in Lambda^4 C^7, i.e. 7-dimensional support!):
        ("C^7: 0123+0456 (same as e0^O5)",     [(0,1,2,3),(0,4,5,6)]),
        ("C^7: 0123+0145+2346",                [(0,1,2,3),(0,1,4,5),(2,3,4,6)]),
        ("C^7: generic in Lambda^4 C^7",       None),
        # Semisimple Cartan combinations:
        ("Cartan p1 (0123+4567)",              cartan_basis[0]),
        ("Cartan p1+p2",                       cartan_basis[0] + cartan_basis[1]),
        ("Cartan p1+2*p2",                     [(t, 1.0) for t in cartan_basis[0]] + [(t, 2.0) for t in cartan_basis[1]]),
        ("Cartan p1+2*p2+3*p3",                [(t, 1.0) for t in cartan_basis[0]] + [(t, 2.0) for t in cartan_basis[1]] + [(t, 3.0) for t in cartan_basis[2]]),
        ("Cartan generic (all 7)",             [(t, float(k+1)) for k, cb in enumerate(cartan_basis) for t in cb]),
        # Nilpotent / mixed forms (sums of 2,3,4 decomposables in C^8):
        ("N1: 0123+0145+0246+1257",            [(0,1,2,3),(0,1,4,5),(0,2,4,6),(1,2,5,7)]),
        ("N2: 0123+0456+1247",                 [(0,1,2,3),(0,4,5,6),(1,2,4,7)]),
        ("N3: 0123+0145+2367 (p2!)",           [(0,1,2,3),(0,1,4,5),(2,3,6,7)]),
        ("N4: 0123+0145+0267+3457",            [(0,1,2,3),(0,1,4,5),(0,2,6,7),(3,4,5,7)]),
    ]
    rng = np.random.default_rng(7)
    for name, terms in schouten7:
        if terms is None:
            vec = np.zeros(70)
            for k, t in enumerate(b4):
                if 7 not in t: vec[k] = rng.standard_normal()
        else:
            vec = make4(terms)
        pdim = gl_orbit_pdim(8, 4, vec)
        M = wedge_matrix(8, 4, 2, vec)
        rk = int(np.linalg.matrix_rank(M, tol=1e-9))
        ker = 28 - rk
        bound = pdim + 3 * ker + 1
        flag = "  <--- >= 84!!" if bound >= 84 else ""
        print(f"  {name:36s} | pdim={pdim:2d}, rk={rk:2d}, ker={ker:2d} | pdim+3*ker+1 = {bound:2d} (vs 84){flag}")

    # CHECK SMOOTH POINT JACOBIAN RANK ON Z(4, 12) (m=168, r=70):
    print("\n  --- CHECKING SMOOTH POINTS ON Z(4, 12) (168 vars, 70 quadrics) ---")
    # U1^V1 + U2^V2 + U3^V3 = 0 in Lambda^4 C^8 (70 eqs, 3*28 = 84 U-vars, 84 V-vars)!
    # Pick random U1, U2, U3 in (Lambda^2 C^8)^3, build 70x84 matrix L_U, pick V in ker(L_U), check full 70x168 Jacobian!
    p2 = list(combinations(range(8), 2))
    idx2 = {t: i for i, t in enumerate(p2)}
    def build_LU(U3):
        # U3 is 3x28; returns 70x84 matrix
        blocks = [wedge_matrix(8, 2, 2, U3[k]) for k in range(3)]
        return np.hstack(blocks)

    U3 = rng.standard_normal((3, 28))
    LU = build_LU(U3)
    U_, S_, Vt_ = np.linalg.svd(LU)
    rk_LU = int(np.sum(S_ > 1e-8 * S_[0]))
    V_vec = Vt_[rk_LU:].T @ rng.standard_normal(84 - rk_LU)
    V3 = V_vec.reshape(3, 28)
    # Full Jacobian at (U3, V3) is [L_V, L_U] (70 x 168)!
    LV = build_LU(V3)
    J_full = np.hstack([LV, LU])
    sv_J = np.linalg.svd(J_full, compute_uv=False)
    print(f"  Random point on Z(4,12): rk(L_U)={rk_LU}/70, rk(J_full)={int(np.sum(sv_J>1e-8*sv_J[0]))}/70, min_sv={sv_J[-1]:.4f}")


def inspect_z511_full_anatomy():
    print("\n=== 2. DEEP STRUCTURAL ANATOMY OF Z_full(5, 11) ===")
    import json
    data = json.load(open("Conjectures/CoupledCluster/data/stage3_certificates.json"))
    # Also generate 5 random smooth points on Z_full(5, 11) and inspect:
    # - 10x15 matrix rank of T : Lambda^2 C^5 -> Lambda^2 C^6
    # - ranks of the individual 10 skew 6x6 matrices A_{ab} in Lambda^2 C^6
    # - ranks of the individual 15 skew 5x5 matrices B_{ij} in Lambda^2 C^5
    d, v = 5, 6
    h2 = list(combinations(range(d), 2)); p2 = list(combinations(range(v), 2))
    h4 = list(combinations(range(d), 4)); p4 = list(combinations(range(v), 4))
    idx_h2 = {t: i for i, t in enumerate(h2)}; idx_p2 = {t: i for i, t in enumerate(p2)}
    m, r = 150, 75
    quad_terms = []
    for I in h4:
        a, b, c, e = I
        h_parts = [((a,b),(c,e), 1), ((a,c),(b,e), -1), ((a,e),(b,c), 1)]
        for J in p4:
            i0,i1,i2,i3 = J
            p_parts = [((i0,i1),(i2,i3), 1), ((i0,i2),(i1,i3), -1), ((i0,i3),(i1,i2), 1)]
            terms = []
            for hA, hB, sh in h_parts:
                ihA, ihB = idx_h2[hA], idx_h2[hB]
                for pA, pB, sp_ in p_parts:
                    ipA, ipB = idx_p2[pA], idx_p2[pB]
                    s = float(sh * sp_)
                    terms.append((ihA*15+ipA, ihB*15+ipB, s)); terms.append((ihA*15+ipB, ihB*15+ipA, s))
            quad_terms.append(terms)

    def eval_q_J(t):
        q = np.zeros(r); J = np.zeros((r, m))
        for qi, terms in enumerate(quad_terms):
            for u, w, s in terms:
                q[qi] += s * t[u] * t[w]; J[qi, u] += s * t[w]; J[qi, w] += s * t[u]
        return q, J

    rng = np.random.default_rng(77)
    for seed in range(5):
        t = rng.standard_normal(m); t /= np.linalg.norm(t)
        for _ in range(45):
            q, J = eval_q_J(t)
            if np.linalg.norm(q) < 1e-13: break
            t += np.linalg.lstsq(J, -q, rcond=1e-10)[0]
        Mat10x15 = t.reshape(10, 15)
        sv10 = np.linalg.svd(Mat10x15, compute_uv=False)
        rk10 = int(np.sum(sv10 > 1e-8 * sv10[0]))
        # Check Pfaffian / skew ranks of the 10 6x6 matrices A_{ab}:
        sk6_rks = []
        for ih in range(10):
            A6 = np.zeros((6, 6))
            for ip, (i, j) in enumerate(p2):
                A6[i, j] = Mat10x15[ih, ip]; A6[j, i] = -Mat10x15[ih, ip]
            sk6_rks.append(int(np.linalg.matrix_rank(A6, tol=1e-8)))
        # Check if the 10 matrices A_{ab} satisfy ANY linear relation in Lambda^2 C^6, or if all 10 span a 10-dim subspace!
        # Also check the 5x75 syzygy matrix L(t) and the 6x6 matrix of Pfaffians/wedges!
        # WAIT: check the 15x15 Gram / wedge pairing of rows of Mat10x15 in Lambda^4 C^6, OR check whether
        # t ^ t ^ t == 0 in Lambda^6 C^6? (No, hole has only 5 dims!)
        # Check dimension of span of {A_{ab} ^ A_{cd}}? No, those are 0 for disjoint ab, cd!
        # What about A_{ab} ^ A_{ac} in Lambda^4 C^6 (sharing 1 hole)?
        # What about 6x6 matrix det(A_{ab}) (Pfaffian^2)?
        print(f"  seed={seed}: rk(Mat_10x15)={rk10}/10 (min_sv={sv10[-1]:.4f}) | skew6_ranks={sk6_rks}")


if __name__ == "__main__":
    attack_z412()
    inspect_z511_full_anatomy()
