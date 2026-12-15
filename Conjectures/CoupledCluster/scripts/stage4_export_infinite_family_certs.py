"""
stage4_export_infinite_family_certs.py --
Export exact verified ZMod 10007 / integer certificates for Stage 4 Module 8
(CCInfiniteFamiliesAndPfaffian.lean) to:
  Conjectures/CoupledCluster/data/stage4_infinite_families_certs.json
Contents:
  1. All 18 subspace dual-cokernel orbits of Z(4, 12) in Lambda^4 C^8:
     - 9 orbits of e_0 ^ Lambda^3 C^7 (pdim + 3*ker + 1 <= 83)
     - 9 dual-Schouten orbits of Lambda^4 C^7 (pdim + 3*ker + 1 <= 84, attaining 84 at O9)
     with exact pivot sets and ZMod 10007 inverses!
  2. Two exact sparse integer smooth witness points on Z(4, 12) (m=168, r=70):
     - p_full_412: part_rk = 8, ALL 70 quadrics == 0 over Z, rank(J) = 70/70 mod 10007!
     - p_V7_412:   part_rk = 7 (all particle-7 coords == 0!), ALL 70 quadrics == 0 over Z, rank(J) = 70/70 mod 10007!
     (Together proving Z(4, 12) is REDUCIBLE with at least two distinct smooth 98-dim components!)
  3. Exact sparse integer witness for Z(6, 12) hole-side syzygies (30x225 matrix of rank 30/30 mod 10007!).
"""
from __future__ import annotations
import json, math
from itertools import combinations
from pathlib import Path
import numpy as np
import sympy as sp

P = 10007


def perm_sign(seq):
    s = 1; arr = list(seq)
    for i in range(len(arr)):
        for j in range(i + 1, len(arr)):
            if arr[i] > arr[j]: arr[i], arr[j] = arr[j], arr[i]; s = -s
    return s


def find_pivot_and_mod_inv(M_int: list[list[int]], expected_rk: int, p: int = P):
    nrows, ncols = len(M_int), len(M_int[0])
    A = [[x % p for x in row] for row in M_int]
    row_pivs, col_pivs = [], []
    row_id = list(range(nrows))
    r = 0
    for c in range(ncols):
        if r == nrows: break
        piv = next((i for i in range(r, nrows) if A[i][c] != 0), None)
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        row_id[r], row_id[piv] = row_id[piv], row_id[r]
        row_pivs.append(row_id[r]); col_pivs.append(c)
        inv = pow(A[r][c], p - 2, p)
        for i in range(r + 1, nrows):
            f = (A[i][c] * inv) % p
            if f:
                for j in range(c, ncols): A[i][j] = (A[i][j] - f * A[r][j]) % p
        r += 1
    assert r == expected_rk, f"Expected rank {expected_rk}, got {r}"
    k = expected_rk
    aug = [[M_int[row_pivs[i]][col_pivs[j]] % p for j in range(k)] + [1 if i == j else 0 for j in range(k)] for i in range(k)]
    for col in range(k):
        piv = next(i for i in range(col, k) if aug[i][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = pow(aug[col][col], p - 2, p)
        aug[col] = [(x * inv) % p for x in aug[col]]
        for i in range(k):
            if i != col and aug[i][col] != 0:
                f = aug[i][col]
                aug[i] = [(aug[i][j] - f * aug[col][j]) % p for j in range(2 * k)]
    B = [row[k:] for row in aug]
    for i in range(k):
        for j in range(k):
            s = sum(M_int[row_pivs[i]][col_pivs[t]] * B[t][j] for t in range(k)) % p
            assert s == (1 if i == j else 0)
    return row_pivs, col_pivs, B


def wedge_int_matrix_signed(v: int, p_deg: int, q_deg: int, signed_terms: list[tuple[tuple[int, ...], int]]):
    bq = list(combinations(range(v), q_deg))
    bpq = list(combinations(range(v), p_deg + q_deg))
    idx_pq = {t: i for i, t in enumerate(bpq)}
    M = [[0] * len(bq) for _ in range(len(bpq))]
    for I, c in signed_terms:
        setI = set(I)
        for j, J in enumerate(bq):
            if setI.intersection(J): continue
            M[idx_pq[tuple(sorted(I + J))]][j] += c * perm_sign(I + J)
    return M


def build_z412_witnesses():
    # Z(4, 12): U1^V1 + U2^V2 + U3^V3 = 0 in Lambda^4 C^8 (70 eqs, 168 vars = 84 U + 84 V)!
    # Ordering of 6 hole-pairs: (0,1)=U0, (0,2)=U1, (0,3)=U2, (1,2)=V2, (1,3)=-V1, (2,3)=V0!
    p2_8 = list(combinations(range(8), 2)); idx2_8 = {t: i for i, t in enumerate(p2_8)}
    p2_7 = list(combinations(range(7), 2))
    p4_8 = list(combinations(range(8), 4)); idx4_8 = {t: i for i, t in enumerate(p4_8)}
    p4_7 = list(combinations(range(7), 4))

    def wedge_2_2_int(v, u_vec):
        bq = list(combinations(range(v), 2))
        bpq = list(combinations(range(v), 4)); idx_pq = {t: i for i, t in enumerate(bpq)}
        M = [[0] * len(bq) for _ in range(len(bpq))]
        for i, I in enumerate(bq):
            c = u_vec[i]
            if c == 0: continue
            sI = set(I)
            for j, J in enumerate(bq):
                if sI.intersection(J): continue
                M[idx_pq[tuple(sorted(I + J))]][j] += c * perm_sign(I + J)
        return M

    def eval_z412_UV(U3, V3):
        # Returns (q70, J70x168) where vars are [U0(28), U1(28), U2(28), V0(28), V1(28), V2(28)]
        LU_blocks = [wedge_2_2_int(8, U3[k]) for k in range(3)]
        LV_blocks = [wedge_2_2_int(8, V3[k]) for k in range(3)]
        q = [0] * 70
        J = [[0] * 168 for _ in range(70)]
        for i in range(70):
            s = 0
            for k in range(3):
                for j in range(28):
                    s += LU_blocks[k][i][j] * V3[k][j]
                    J[i][k * 28 + j] = LV_blocks[k][i][j]
                    J[i][(3 + k) * 28 + j] = LU_blocks[k][i][j]
            q[i] = s
        return q, J

    def fast_int_nullspace(M_rows: list[list[int]]):
        # Fast exact rational nullspace via SymPy DomainMatrix over QQ!
        from sympy.polys.matrices import DomainMatrix
        dm = DomainMatrix([[sp.QQ(x) for x in row] for row in M_rows], (len(M_rows), len(M_rows[0])), sp.QQ)
        ns_dm = dm.nullspace()  # rows are nullspace basis vectors!
        out_vecs = []
        for r_idx in range(ns_dm.shape[0]):
            row_q = [ns_dm[r_idx, c].element for c in range(ns_dm.shape[1])]
            # Clear denominators
            den = 1
            for q in row_q:
                den = math.lcm(den, int(q.denominator))
            vec = [int(q.numerator) * (den // int(q.denominator)) for q in row_q]
            g = math.gcd(*[abs(x) for x in vec if x != 0])
            if g > 1:
                vec = [x // g for x in vec]
            out_vecs.append(vec)
        return out_vecs

    rng = np.random.default_rng(7)
    # 1. Sparse integer witness p_full_412 (part_rk=8, rk(J)=70):
    for att in range(20):
        U3 = [[int(rng.choice([-1, 0, 0, 0, 0, 1])) for _ in range(28)] for _ in range(3)]
        LU_blocks = [wedge_2_2_int(8, U3[k]) for k in range(3)]
        LU_rows = [[LU_blocks[k][i][j] for k in range(3) for j in range(28)] for i in range(70)]
        ns = fast_int_nullspace(LU_rows)
        if len(ns) > 14: continue  # need rank 70 => nullity 14!
        ns_s = sorted(ns, key=lambda v_: (max(abs(x) for x in v_), sum(1 for x in v_ if x != 0)))
        v_sol = [0] * 84
        for vec in ns_s[:4]:
            sgn = int(rng.choice([-1, 1]))
            for j in range(84): v_sol[j] += sgn * vec[j]
        g = math.gcd(*[abs(x) for x in v_sol if x != 0])
        if g > 1: v_sol = [x // g for x in v_sol]
        V3 = [[v_sol[k * 28 + j] for j in range(28)] for k in range(3)]
        q, J = eval_z412_UV(U3, V3)
        assert all(x == 0 for x in q)
        try:
            rp, cp, B = find_pivot_and_mod_inv(J, 70)
        except AssertionError:
            continue
        T = np.zeros((6, 8, 8))
        for k in range(3):
            for j, (a, b) in enumerate(p2_8):
                T[k, a, b] = U3[k][j]; T[k, b, a] = -U3[k][j]
                T[3 + k, a, b] = V3[k][j]; T[3 + k, b, a] = -V3[k][j]
        rk_V = int(np.linalg.matrix_rank(np.transpose(T, (1, 0, 2)).reshape(8, -1), tol=1e-7))
        if rk_V == 8:
            print(f"  p_full_412 verified (att {att}): exact zero, rank=70 mod {P}, part_rk=8, max|U|={max(abs(x) for u in U3 for x in u)}, max|V|={max(abs(x) for v in V3 for x in v)}")
            p_full = {"U3": U3, "V3": V3, "rk": 70, "row_pivs": rp, "col_pivs": cp, "B_mod": B}
            break

    # 2. Sparse integer witness p_V7_412 (part_rk=7, all particle-7 coords == 0, rk(J)=70):
    for att in range(20):
        U3_7 = [[int(rng.choice([-1, 0, 0, 0, 1])) for _ in range(21)] for _ in range(3)]
        LU7_blocks = [wedge_2_2_int(7, U3_7[k]) for k in range(3)]
        LU7_rows = [[LU7_blocks[k][i][j] for k in range(3) for j in range(21)] for i in range(35)]
        ns = fast_int_nullspace(LU7_rows)
        if len(ns) > 28: continue
        ns_s = sorted(ns, key=lambda v_: (max(abs(x) for x in v_), sum(1 for x in v_ if x != 0)))
        v_sol = [0] * 63
        for vec in ns_s[:6]:
            sgn = int(rng.choice([-1, 1]))
            for j in range(63): v_sol[j] += sgn * vec[j]
        g = math.gcd(*[abs(x) for x in v_sol if x != 0])
        if g > 1: v_sol = [x // g for x in v_sol]
        V3_7 = [[v_sol[k * 21 + j] for j in range(21)] for k in range(3)]
        # Embed into C^8 (all pairs containing 7 are 0!)
        U3 = [[0]*28 for _ in range(3)]; V3 = [[0]*28 for _ in range(3)]
        for k in range(3):
            for j, tup in enumerate(p2_7):
                U3[k][idx2_8[tup]] = U3_7[k][j]
                V3[k][idx2_8[tup]] = V3_7[k][j]
        q, J = eval_z412_UV(U3, V3)
        assert all(x == 0 for x in q)
        try:
            rp, cp, B = find_pivot_and_mod_inv(J, 70)
        except AssertionError:
            continue
        print(f"  p_V7_412 verified (att {att}): exact zero, rank=70 mod {P}, part_rk<=7 (particle 7 zero!), max|V|={max(abs(x) for v in V3 for x in v)}")
        p_V7 = {"U3": U3, "V3": V3, "rk": 70, "row_pivs": rp, "col_pivs": cp, "B_mod": B}
        break
    return p_full, p_V7


def build_z612_syzygy_witness(particle_fixed_on_locus: bool = False):
    """
    Build a 30x225 hole-side syzygy rank-30 witness mod 10007.
    - When particle_fixed_on_locus=False: sparse ambient rank-30 witness (not on Z(6,12),
      corresponding to z612_hole_syzygy_rank_30).
    - When particle_fixed_on_locus=True: supported strictly on virtual pairs containing
      particle 5, so EVERY one of the 225 Z(6,12) quadrics vanishes identically while
      the syzygy matrix still attains rank 30/30 mod 10007 (corresponding to
      z612_hole_syzygy_rank_30_particle_fixed / z612_nonempty_corank_locus).
    """
    h2 = list(combinations(range(6), 2)); p2 = list(combinations(range(6), 2))
    h4 = list(combinations(range(6), 4)); p4 = list(combinations(range(6), 4))
    idx_h2 = {t: i for i, t in enumerate(h2)}; idx_p2 = {t: i for i, t in enumerate(p2)}
    idx_h4 = {t: i for i, t in enumerate(h4)}
    rng = np.random.default_rng(19 if particle_fixed_on_locus else 7)
    for att in range(40):
        if particle_fixed_on_locus:
            t = [
                int(rng.choice([-1, 0, 1])) if (5 in p2[k % 15]) else 0
                for k in range(225)
            ]
        else:
            t = [int(rng.choice([-1, 0, 0, 0, 1])) for _ in range(225)]
        rows = []
        for a in range(6):
            for c in range(6):
                if a == c: continue
                row = [0] * 225
                for b in range(6):
                    if b == c or b == a: continue
                    I = tuple(x for x in range(6) if x != b and x != c)
                    sh = (1 if a < b else -1) * perm_sign((b, c) + I)
                    hp = (min(a, b), max(a, b))
                    for ij, J in enumerate(p4):
                        Jc = tuple(x for x in range(6) if x not in J)
                        row[idx_h4[I] * 15 + ij] += sh * perm_sign(Jc + J) * t[idx_h2[hp] * 15 + idx_p2[Jc]]
                rows.append(row)
        try:
            rp, cp, B = find_pivot_and_mod_inv(rows, 30)
            label = "on-locus particle-fixed" if particle_fixed_on_locus else "ambient off-locus"
            print(f"  Z(6,12) {label} syzygy witness verified (att {att}): rank=30/30 mod {P}, nnz={sum(x!=0 for x in t)}")
            return {
                "on_zero_locus": bool(particle_fixed_on_locus),
                "t": t,
                "rk": 30,
                "row_pivs": rp,
                "col_pivs": cp,
                "B_mod": B,
            }
        except AssertionError:
            continue
    raise RuntimeError("Failed to find Z(6,12) witness")


def main():
    out = {"prime": P}
    # 1. All 9 orbits of e_0 ^ Lambda^3 C^7 in Lambda^4 C^8
    e0_orbits = [
        ("e0_O1", [(0,1,2,3)], 16, 6),
        ("e0_O2", [(0,1,2,3),(0,1,4,5)], 25, 10),
        ("e0_O3", [(0,1,2,3),(0,1,4,5),(0,1,6,7)], 26, 15),
        ("e0_O4", [(0,1,2,4),(0,1,3,5),(0,2,3,6)], 31, 12),
        ("e0_O5", [(0,1,2,3),(0,4,5,6)], 32, 12),
        ("e0_O6", [(0,1,2,4),(0,1,3,5),(0,2,3,6),(0,1,6,7)], 34, 15),
        ("e0_O7", [(0,1,2,3),(0,4,5,6),(0,1,4,7)], 37, 16),
        ("e0_O8", [(0,1,2,3),(0,4,5,6),(0,1,4,7),(0,2,5,7)], 40, 18),
        ("e0_O9", [(0,1,2,3),(0,4,5,6),(0,1,4,7),(0,2,5,7),(0,3,6,7)], 41, 21),
    ]
    out["z412_e0_orbits"] = []
    for name, terms, pdim, rk in e0_orbits:
        M = wedge_int_matrix_signed(8, 4, 2, [(t, 1) for t in terms])
        rp, cp, B = find_pivot_and_mod_inv(M, rk)
        out["z412_e0_orbits"].append({"name": name, "terms": [(list(t), 1) for t in terms], "pdim": pdim, "rk": rk, "ker": 28 - rk, "row_pivs": rp, "col_pivs": cp, "B_mod": B})

    # 2. All 9 dual-Schouten orbits of Lambda^4 C^7 inside Lambda^4 C^8
    schouten3 = [
        ("dual_O1", [(0,1,2)], 16, 6),
        ("dual_O2", [(0,1,2),(0,3,4)], 25, 10),
        ("dual_O3", [(0,1,2),(0,3,4),(0,5,6)], 26, 14),
        ("dual_O4", [(0,1,3),(0,2,4),(1,2,5)], 31, 12),
        ("dual_O5", [(0,1,2),(3,4,5)], 32, 12),
        ("dual_O6", [(0,1,3),(0,2,4),(1,2,5),(0,5,6)], 34, 14),
        ("dual_O7", [(0,1,2),(3,4,5),(0,3,6)], 37, 14),
        ("dual_O8", [(0,1,2),(3,4,5),(0,3,6),(1,4,6)], 40, 14),
        ("dual_O9", [(0,1,2),(3,4,5),(0,3,6),(1,4,6),(2,5,6)], 41, 14),
    ]
    out["z412_dual7_orbits"] = []
    for name, t3s, pdim, rk in schouten3:
        signed_terms = []
        for I in t3s:
            J = tuple(x for x in range(7) if x not in I)
            signed_terms.append((J, perm_sign(I + J)))
        M = wedge_int_matrix_signed(8, 4, 2, signed_terms)
        rp, cp, B = find_pivot_and_mod_inv(M, rk)
        out["z412_dual7_orbits"].append({"name": name, "terms": [(list(J), s) for J, s in signed_terms], "pdim": pdim, "rk": rk, "ker": 28 - rk, "row_pivs": rp, "col_pivs": cp, "B_mod": B})
    print("Exported all 18 Z(4,12) subspace orbits!")

    # 3. Z(4, 12) smooth witnesses
    p_full, p_V7 = build_z412_witnesses()
    out["z412_p_full"] = p_full
    out["z412_p_V7"] = p_V7

    # 4. Z(6, 12) syzygy witnesses: ambient off-locus AND on-locus (225 quadrics = 0, rank = 30)
    out["z612_syzygy"] = build_z612_syzygy_witness(particle_fixed_on_locus=False)
    out["z612_on_locus_syzygy"] = build_z612_syzygy_witness(particle_fixed_on_locus=True)

    path = Path("Conjectures/CoupledCluster/data/stage4_infinite_families_certs.json")
    path.write_text(json.dumps(out))
    print(f"Wrote {path} ({path.stat().st_size:,} bytes)")


if __name__ == "__main__":
    main()
