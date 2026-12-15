"""
verify_z511_pfaffian_f10007.py --
Reproducibly compute the reduced Pfaffian polynomial Pf(B_bar(X(s))) over F_10007
along three deterministic generic affine lines X(s) = (U0 + s U1, V0 + s V1) lying
identically inside Z(4,10)(F_10007) (with both U and V varying linearly in s), where
B(X) is the exact 60x60 skew-symmetric fiber operator matching z511FiberMatrix in
CCInfiniteFamiliesAndPfaffian.lean.

On the dense open locus of Z(4,10) where the 60x4 canonical kernel matrix K(X) has
full rank 4 (so B(X) has a 4-dimensional canonical kernel linear in X), the Pfaffian
of a 56x56 principal submatrix B_keep(X(s)) (evaluated directly via skew Gaussian
elimination at 30 points s = 1..30) equals det(K_drop(X(s))) * Pf(B_bar(X(s))) up to
a nonzero scalar. Exact polynomial division by det(K_drop(X(s))) yields the exact
reduced Pfaffian polynomial in F_10007[s] of degree 24.

Output: Conjectures/CoupledCluster/data/stage4_z511_pfaffian_f10007.json
"""
from __future__ import annotations
import json
from itertools import combinations
from pathlib import Path
import numpy as np
import sympy as sp

P = 10007
H2 = list(combinations(range(4), 2))
V2 = list(combinations(range(6), 2))
V4 = list(combinations(range(6), 4))
IDX_H2 = {t: i for i, t in enumerate(H2)}
IDX_V2 = {t: i for i, t in enumerate(V2)}
IDX_V4 = {t: i for i, t in enumerate(V4)}


def perm_sign(seq) -> int:
    s = 1
    arr = list(seq)
    for i in range(len(arr)):
        for j in range(i + 1, len(arr)):
            if arr[i] > arr[j]:
                arr[i], arr[j] = arr[j], arr[i]
                s = -s
    return s


def build_B_mod_p(x90: list[int]) -> list[list[int]]:
    """Exact 60x60 skew-symmetric matrix z511FiberMatrix(x) mod P."""
    B = [[0] * 60 for _ in range(60)]
    for i in range(60):
        a, pi = divmod(i, 15)
        u = V2[pi]
        set_u = set(u)
        for j in range(60):
            b, pj = divmod(j, 15)
            if a == b:
                continue
            v = V2[pj]
            if set_u.intersection(v):
                continue
            h = tuple(k for k in range(4) if k != a and k != b)
            w = tuple(k for k in range(6) if k not in set_u and k not in v)
            idx_x = IDX_H2[h] * 15 + IDX_V2[w]
            sgn = perm_sign(h + (a, b)) * perm_sign(w + u + v)
            B[i][j] = (sgn * x90[idx_x]) % P
    return B


def build_K_mod_p(x90: list[int]) -> list[list[int]]:
    """Canonical 60x4 kernel matrix K(X) (columns indexed by hole c in 0..3) satisfying B(X) K(X) = 0 on Z(4,10)."""
    # For c in {0,1,2,3}, entry (a, pi) is sign * x_{ordered(c,a), pi} (0 if a == c).
    K = [[0] * 4 for _ in range(60)]
    for c in range(4):
        for a in range(4):
            if a == c:
                continue
            pair = (c, a) if c < a else (a, c)
            sgn = 1 if c < a else -1
            hi = IDX_H2[pair]
            for pi in range(15):
                K[a * 15 + pi][c] = (sgn * x90[hi * 15 + pi]) % P
    return K


def z410_eval_mod_p(x90: list[int]) -> list[int]:
    """Evaluate all 15 Z(4,10) quadrics mod P."""
    h_parts = [((0, 1), (2, 3), 1), ((0, 2), (1, 3), -1), ((0, 3), (1, 2), 1)]
    out = []
    for J in V4:
        j0, j1, j2, j3 = J
        p_parts = [((j0, j1), (j2, j3), 1), ((j0, j2), (j1, j3), -1), ((j0, j3), (j1, j2), 1)]
        val = 0
        for hA, hB, sh in h_parts:
            ihA, ihB = IDX_H2[hA], IDX_H2[hB]
            for pA, pB, sp_ in p_parts:
                ipA, ipB = IDX_V2[pA], IDX_V2[pB]
                val += sh * sp_ * (x90[ihA * 15 + ipA] * x90[ihB * 15 + ipB] +
                                   x90[ihA * 15 + ipB] * x90[ihB * 15 + ipA])
        out.append(val % P)
    return out


def det_mod_p(M: list[list[int]]) -> int:
    """Exact determinant mod P via Gaussian elimination."""
    n = len(M)
    A = [row[:] for row in M]
    det = 1
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if A[r][col] % P != 0:
                piv = r
                break
        if piv == -1:
            return 0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = (-det) % P
        pv = A[col][col] % P
        det = (det * pv) % P
        inv_pv = pow(pv, P - 2, P)
        row_c = A[col]
        for r in range(col + 1, n):
            f = A[r][col] % P
            if f:
                mul = (f * inv_pv) % P
                row_r = A[r]
                for k in range(col + 1, n):
                    row_r[k] = (row_r[k] - mul * row_c[k]) % P
    return det


def pfaffian_mod_p(M: list[list[int]]) -> int:
    """Exact Pfaffian of an even-sized skew-symmetric matrix mod P via skew Gaussian elimination."""
    n = len(M)
    assert n % 2 == 0
    A = [row[:] for row in M]
    pf = 1
    for k in range(0, n, 2):
        piv = -1
        for j in range(k + 1, n):
            if A[k][j] % P != 0:
                piv = j
                break
        if piv == -1:
            return 0
        if piv != k + 1:
            # Simultaneous row & column swap of (k+1) and piv multiplies Pfaffian by -1
            A[k + 1], A[piv] = A[piv], A[k + 1]
            for r in range(n):
                A[r][k + 1], A[r][piv] = A[r][piv], A[r][k + 1]
            pf = (-pf) % P
        a = A[k][k + 1] % P
        pf = (pf * a) % P
        inv_a = pow(a, P - 2, P)
        # Congruence update on trailing block (k+2 .. n-1):
        # A[i][j] -= inv_a * (A[k][i]*A[k+1][j] - A[k+1][i]*A[k][j])
        # Wait: since A[k][k+1] = a, A[k+1][k] = -a, eliminating row/col k and k+1:
        # C_i = A[k][i], D_i = A[k+1][i];
        # Schur complement: A[i][j] - [C_i, D_i] [[0, a], [-a, 0]]^{-1} [-C_j, -D_j]^T
        # [[0,a],[-a,0]]^{-1} = inv_a * [[0,-1],[1,0]].
        # [C_i, D_i] * [[0,-1],[1,0]] * [-C_j, -D_j]^T = [D_i, -C_i] * [-C_j, -D_j]^T = -D_i C_j + C_i D_j.
        # So A_new[i][j] = A[i][j] - inv_a * (C_i D_j - D_i C_j) = A[i][j] + inv_a * (D_i C_j - C_i D_j).
        C_row = [A[k][i] % P for i in range(n)]
        D_row = [A[k + 1][i] % P for i in range(n)]
        for i in range(k + 2, n):
            ci, di = C_row[i], D_row[i]
            if ci == 0 and di == 0:
                continue
            row_i = A[i]
            for j in range(i + 1, n):
                upd = (inv_a * (di * C_row[j] - ci * D_row[j])) % P
                val = (row_i[j] + upd) % P
                row_i[j] = val
                A[j][i] = (-val) % P
    return pf


def lagrange_interp_mod_p(xs: list[int], ys: list[int], s_sym):
    """Exact polynomial interpolation over F_P."""
    k = len(xs)
    poly = sp.Poly(0, s_sym, modulus=P)
    for i in range(k):
        num = sp.Poly(1, s_sym, modulus=P)
        den = 1
        xi = xs[i]
        for j in range(k):
            if i == j:
                continue
            xj = xs[j]
            num = num * sp.Poly(s_sym - xj, s_sym, modulus=P)
            den = (den * (xi - xj)) % P
        scale = (ys[i] * pow(den, P - 2, P)) % P
        poly = poly + num * scale
    return poly


def build_LU_mod_p(U: list[int]) -> list[list[int]]:
    L = [[0] * 45 for _ in range(15)]
    h_parts = [((0, 1), (2, 3), 1, 0, 0), ((0, 2), (1, 3), -1, 1, 1), ((0, 3), (1, 2), 1, 2, 2)]
    for qi, J in enumerate(V4):
        j0, j1, j2, j3 = J
        p_parts = [((j0, j1), (j2, j3), 1), ((j0, j2), (j1, j3), -1), ((j0, j3), (j1, j2), 1)]
        for _, _, sh, iu, iv in h_parts:
            for pA, pB, sp_ in p_parts:
                ipA, ipB = IDX_V2[pA], IDX_V2[pB]
                L[qi][iv * 15 + ipB] = (L[qi][iv * 15 + ipB] + sh * sp_ * U[iu * 15 + ipA]) % P
                L[qi][iv * 15 + ipA] = (L[qi][iv * 15 + ipA] + sh * sp_ * U[iu * 15 + ipB]) % P
    return L


def sample_z410_line_mod_p(seed: int):
    """
    Sample a deterministic GENERIC affine line X(s) = (U0 + s U1, V0 + s V1) lying
    identically in Z(4,10)(F_P), where BOTH X0 = (U0, V0) and X1 = (U1, V1) are generic
    points of Z(4,10)(F_P):
      L_{U0}(V0) = 0,  L_{U1}(V1) = 0,  and  L_{U0}(V1) = -L_{U1}(V0).
    """
    rng = np.random.default_rng(seed)
    U0 = [int(v) for v in rng.integers(1, P, size=45)]
    U1 = [int(v) for v in rng.integers(1, P, size=45)]
    L0 = build_LU_mod_p(U0)
    L1 = build_LU_mod_p(U1)

    # 1. Pick a generic V0 in ker(L0) (dim 30)
    dm0 = sp.polys.matrices.DomainMatrix([[sp.GF(P)(v) for v in row] for row in L0], (15, 45), sp.GF(P))
    ns0 = dm0.nullspace().to_Matrix()
    assert ns0.rows == 30
    c0 = [int(v) for v in rng.integers(1, P, size=30)]
    V0 = [sum(c0[r] * int(ns0[r, j]) for r in range(30)) % P for j in range(45)]

    # 2. Solve [L0; L1] * V1 = [-L1 * V0; 0] (30 linear equations in 45 unknowns => 15-dim affine space!)
    rhs = [(-sum(L1[r][j] * V0[j] for j in range(45))) % P for r in range(15)] + [0] * 15
    M_aug = [L0[r] + [rhs[r]] for r in range(15)] + [L1[r] + [rhs[15 + r]] for r in range(15)]
    # RREF over F_P
    A = [row[:] for row in M_aug]
    piv_cols = []
    row_idx = 0
    for col in range(45):
        piv = -1
        for r in range(row_idx, 30):
            if A[r][col] % P != 0:
                piv = r
                break
        if piv == -1:
            continue
        A[row_idx], A[piv] = A[piv], A[row_idx]
        inv_pv = pow(A[row_idx][col] % P, P - 2, P)
        A[row_idx] = [(v * inv_pv) % P for v in A[row_idx]]
        for r in range(30):
            if r != row_idx and A[r][col] % P != 0:
                f = A[r][col] % P
                A[r] = [(A[r][k] - f * A[row_idx][k]) % P for k in range(46)]
        piv_cols.append(col)
        row_idx += 1
    assert len(piv_cols) == 30
    free_cols = [c for c in range(45) if c not in piv_cols]
    V1 = [0] * 45
    for c in free_cols:
        V1[c] = int(rng.integers(1, P))
    for r, pc in enumerate(piv_cols):
        val = A[r][45]
        for fc in free_cols:
            val = (val - A[r][fc] * V1[fc]) % P
        V1[pc] = val

    def make_x90(u45, v45):
        x = [0] * 90
        for p_i in range(15):
            x[0 * 15 + p_i] = u45[0 * 15 + p_i]
            x[1 * 15 + p_i] = u45[1 * 15 + p_i]
            x[2 * 15 + p_i] = u45[2 * 15 + p_i]
            x[5 * 15 + p_i] = v45[0 * 15 + p_i]
            x[4 * 15 + p_i] = v45[1 * 15 + p_i]
            x[3 * 15 + p_i] = v45[2 * 15 + p_i]
        return x

    X0 = make_x90(U0, V0)
    X1 = make_x90(U1, V1)
    for s in [0, 1, 2, 7]:
        xs = [(X0[k] + s * X1[k]) % P for k in range(90)]
        assert all(v == 0 for v in z410_eval_mod_p(xs))
    return X0, X1


def main():
    s = sp.Symbol("s")
    # Pick 4 fixed rows to drop (one from each hole block: 0, 15, 30, 45)
    drop = [0, 15, 30, 45]
    keep = [i for i in range(60) if i not in drop]
    records = []
    for idx_line, seed in enumerate([101, 202, 303], start=1):
        X0, X1 = sample_z410_line_mod_p(seed)
        # Verify B(X0) * K(X0) == 0 mod P
        B0 = build_B_mod_p(X0)
        K0 = build_K_mod_p(X0)
        for r in range(60):
            for c in range(4):
                assert sum(B0[r][k] * K0[k][c] for k in range(60)) % P == 0
        # Evaluate Pf(B_keep(X(s))) (degree <= 28) and det(K_drop(X(s))) (degree <= 4)
        # directly at 30 points s = 1..30 and interpolate over F_10007.
        pts = list(range(1, 31))
        pf_vals = []
        kdet_vals = []
        for sv in pts:
            xs = [(X0[k] + sv * X1[k]) % P for k in range(90)]
            Bs = build_B_mod_p(xs)
            Ks = build_K_mod_p(xs)
            Bsub = [[Bs[r][c] for c in keep] for r in keep]
            Ksub = [[Ks[r][c] for c in range(4)] for r in drop]
            pf_vals.append(pfaffian_mod_p(Bsub))
            kdet_vals.append(det_mod_p(Ksub))
        pf_poly = lagrange_interp_mod_p(pts, pf_vals, s)
        kdet_poly = lagrange_interp_mod_p(pts, kdet_vals, s)
        q_poly, r_poly = sp.div(pf_poly, kdet_poly, domain=sp.GF(P))
        assert r_poly.is_zero, f"Nonzero remainder on line {idx_line}!"
        q_monic = q_poly.monic()
        lc, factors = sp.factor_list(q_monic.as_expr(), s, modulus=P)
        fac_degs = [(sp.Poly(f, s, modulus=P).degree(), mult) for f, mult in factors]
        print(f"Line {idx_line} (seed={seed}): deg(Pf_sub)={pf_poly.degree()}, deg(K_det)={kdet_poly.degree()}, "
              f"deg(Pf_red)={q_monic.degree()}, factor_degrees={fac_degs}")
        records.append({
            "line_id": idx_line,
            "seed": seed,
            "modulus": P,
            "drop_indices": drop,
            "deg_pf_56x56": int(pf_poly.degree()),
            "deg_kernel_4x4": int(kdet_poly.degree()),
            "deg_reduced_pfaffian": int(q_monic.degree()),
            "factor_degrees_and_multiplicities": [[int(d), int(m)] for d, m in fac_degs],
            "reduced_pfaffian_monic_coeffs_desc": [int(c) for c in q_monic.all_coeffs()],
        })

    out_path = Path("Conjectures/CoupledCluster/data/stage4_z511_pfaffian_f10007.json")
    out_path.write_text(json.dumps({"modulus": P, "lines": records}, indent=2))
    print(f"Saved {out_path}")


if __name__ == "__main__":
    main()
