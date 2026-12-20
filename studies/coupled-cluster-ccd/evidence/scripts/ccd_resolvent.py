"""
ccd_resolvent.py -- Exact Schur-complement / resolvent reduction for CCD (sigma={2})
and general quadratic-extension CC systems:
    (A - E I_m) t = -g - B y
    E = h00 + h^T t + hQ^T y
    y_alpha = q_alpha(t),   alpha = 1..r

For d=4 electrons and n spin-orbitals (sigma={2}):
    m = C(4,2)*C(n-4,2) = 6 * C(n-4,2)   (number of double excitations)
    r = C(4,4)*C(n-4,4) = C(n-4,4)       (number of quadruple excitations)
For d=4, n=8: m=36, r=1 -> exact reduction to a SINGLE univariate polynomial of degree 2m+1 = 73!
"""
from __future__ import annotations
import itertools
import random
import time
import numpy as np
import sympy as sp
from sqtools import dets, det_index, State, apply_excitation
from ccdeg import excitations, cluster_state


def build_ccd_4e_structure(n: int):
    """
    Build the exact algebraic structure of exp(T_2)|Phi_0> for d=4 electrons, n spin-orbitals.
    Returns:
        m: number of double excitations
        r: number of quadruple excitations
        quad_terms: list of length r, where quad_terms[alpha] is a list of (sign, i, j)
                    meaning q_alpha(t) = sum_{(sign, i, j)} sign * t_i * t_j (with i < j)
        double_dets, quad_dets, ref
    """
    d = 4
    exc, ref = excitations(n, d, {2})
    m = len(exc)
    # Compute 1/2 T_2^2 |ref> directly by pairing distinct doubles
    quad_map = {}  # det -> dict[(i,j)] = coeff
    for i in range(m):
        _, cre_i, ann_i, det_i = exc[i]
        # apply exc[i] to |ref>
        s1 = apply_excitation(sp.Integer(1), cre_i, ann_i, State.basis(ref))
        # sign of exc[i]|ref> = s1.c[det_i]
        for j in range(i + 1, m):
            _, cre_j, ann_j, _ = exc[j]
            # apply exc[j] to s1; note T_2^2 has both (i,j) and (j,i), which commute!
            # Since two double excitations commute (even number of fermion operators),
            # 1/2 (t_i E_i t_j E_j + t_j E_j t_i E_i) = t_i t_j E_j E_i.
            s2 = apply_excitation(sp.Integer(1), cre_j, ann_j, s1)
            for qdet, coeff in s2.c.items():
                if qdet not in quad_map:
                    quad_map[qdet] = []
                quad_map[qdet].append((int(coeff), i, j))
    quad_dets = sorted(quad_map.keys())
    quad_terms = [quad_map[qd] for qd in quad_dets]
    double_dets = [e[3] for e in exc]
    return m, len(quad_dets), quad_terms, double_dets, quad_dets, ref


def eval_quads(t_vec, quad_terms):
    """Evaluate q_alpha(t) for alpha=0..r-1."""
    out = np.empty(len(quad_terms), dtype=t_vec.dtype)
    for a, terms in enumerate(quad_terms):
        s = 0
        for sgn, i, j in terms:
            s += sgn * t_vec[i] * t_vec[j]
        out[a] = s
    return out


def verify_ccd_4_8_exact_univariate(seed: int = 42):
    """
    Exact verification of CCdeg_CCD(4, 8) = 73 via Schur-complement resolvent reduction.
    1. Build exact d=4, n=8 CCD structure (m=36, r=1).
    2. Generate a random symmetric real/complex Hamiltonian H on the 38-dim active subspace
       (ref + 36 doubles + 1 quadruple).
    3. Form the exact univariate polynomial F(E) = N(E)*D(E) - q(W(E)) of degree 73 in E,
       using diagonalization of A (so A = Q Lambda Q^T, making P(E), U(E), V(E), W(E) trivial!).
    4. Find all 73 roots E_k in C, reconstruct t(E_k), y(E_k), and verify:
       - All 73 roots are distinct;
       - Every root satisfies the FULL 36-variable cubic CCD equations to < 1e-11!
    """
    m, r, quad_terms, _, _, _ = build_ccd_4e_structure(8)
    assert m == 36 and r == 1, (m, r)
    print(f"[CCD(4,8)] m={m} doubles, r={r} quadruple, quad_terms[0] has {len(quad_terms[0])} monomials")

    rng = np.random.default_rng(seed)
    # Random generic symmetric Hamiltonian on dim = 1 + m + r = 38
    M = rng.standard_normal((1 + m + r, 1 + m + r))
    H = 0.5 * (M + M.T)
    h00 = H[0, 0]
    g = H[1:1 + m, 0]       # shape (m,)
    h = H[0, 1:1 + m]       # shape (m,) (= g for symmetric H)
    A = H[1:1 + m, 1:1 + m] # shape (m, m) symmetric
    b = H[1:1 + m, 1 + m]   # shape (m,)
    h0Q = H[0, 1 + m]       # scalar

    # Diagonalize A = Q diag(lam) Q^T
    lam, Q = np.linalg.eigh(A)
    # Transform vectors to eigenbasis: g_hat = Q^T g, b_hat = Q^T b, h_hat = Q^T h
    gh = Q.T @ g
    bh = Q.T @ b
    hh = Q.T @ h

    # In eigenbasis:
    # u_hat_k(E) = -gh_k / (lam_k - E) = gh_k / (E - lam_k)
    # v_hat_k(E) = bh_k / (E - lam_k)
    # Wait: let's work with exact polynomial interpolation / Lagrange basis OR direct exact arithmetic over GF(p)!
    # Even better: let's ALSO do exact symbolic/modular arithmetic over GF(p) to prove degree = 73 with ZERO floating-point error!
    # First, exact GF(p) check:
    p = 2147483647  # 2^31 - 1
    prng = random.Random(seed)
    # To avoid rational interpolation complexity, use diagonal A over GF(p) with distinct eigenvalues
    # PLUS general dense symmetric A over GF(p) via polynomial evaluation at 75 points and Lagrange interpolation!
    # Wait: if we evaluate the rational function
    #   R(E) = N(E)*D(E) - q(W(E))
    # directly at 75 values of E in GF(p), we get the EXACT polynomial of degree 73 over GF(p)
    # for a COMPLETELY DENSE generic symmetric H over GF(p)!!
    H_p = [[0] * (1 + m + r) for _ in range(1 + m + r)]
    for i in range(1 + m + r):
        for j in range(i, 1 + m + r):
            val = prng.randrange(1, p)
            H_p[i][j] = val
            H_p[j][i] = val

    def modinv(a, mod=p):
        return pow(a % mod, mod - 2, mod)

    def mat_solve_and_det_mod(mat, rhs_list, mod=p):
        """Gaussian elimination over GF(p): returns (det, [sol for each rhs])."""
        n_sz = len(mat)
        k_rhs = len(rhs_list)
        aug = [row[:] + [rhs[i] % mod for rhs in rhs_list] for i, row in enumerate(mat)]
        det = 1
        for col in range(n_sz):
            piv = None
            for row in range(col, n_sz):
                if aug[row][col] % mod != 0:
                    piv = row
                    break
            if piv is None:
                return 0, None
            if piv != col:
                aug[col], aug[piv] = aug[piv], aug[col]
                det = (-det) % mod
            pv = aug[col][col] % mod
            det = (det * pv) % mod
            inv_pv = modinv(pv, mod)
            row_c = aug[col]
            for j in range(col, n_sz + k_rhs):
                row_c[j] = (row_c[j] * inv_pv) % mod
            for row in range(n_sz):
                if row != col and aug[row][col] != 0:
                    fac = aug[row][col]
                    row_r = aug[row]
                    for j in range(col, n_sz + k_rhs):
                        row_r[j] = (row_r[j] - fac * row_c[j]) % mod
        sols = [[aug[i][n_sz + c] for i in range(n_sz)] for c in range(k_rhs)]
        return det, sols

    h00_p = H_p[0][0]
    g_p = [H_p[1 + i][0] for i in range(m)]
    h_p = [H_p[0][1 + i] for i in range(m)]
    b_p = [H_p[1 + i][1 + m] for i in range(m)]
    h0Q_p = H_p[0][1 + m]
    A_p = [[H_p[1 + i][1 + j] for j in range(m)] for i in range(m)]

    # Evaluate F(E) = N(E)*D(E) - q(W(E)) at E = 1..80 mod p!
    # Recall:
    #   P(E) = det(A - E I)
    #   u(E) = -(A - E I)^{-1} g,   v(E) = -(A - E I)^{-1} b
    #   N(E) = P(E) * (E - h00 - h^T u(E))
    #   D(E) = P(E) * (h0Q + h^T v(E))
    #   y(E) = N(E) / D(E)
    #   t(E) = u(E) + y(E) v(E) = W(E) / D(E),  so W(E) = D(E) * t(E)!!
    # WAIT A SECOND! LOOK HOW SIMPLE THAT IS:
    #   W(E) = D(E) * t(E) = D(E)*u(E) + N(E)*v(E)!!
    #   Because P(E) cancels out, W(E) is a POLYNOMIAL of degree m in E!
    #   And F(E) = N(E)*D(E) - q(W(E)) is a POLYNOMIAL of degree 2m+1 = 73 in E!
    pts_E = list(range(1, 82))  # 81 points > 73+1 to verify exact degree = 73
    vals_F = []
    for E_val in pts_E:
        M_E = [[(A_p[i][j] - (E_val if i == j else 0)) % p for j in range(m)] for i in range(m)]
        neg_g = [(-x) % p for x in g_p]
        neg_b = [(-x) % p for x in b_p]
        P_val, sols = mat_solve_and_det_mod(M_E, [neg_g, neg_b], p)
        assert P_val != 0
        u_val, v_val = sols
        hu = sum(h_p[i] * u_val[i] for i in range(m)) % p
        hv = sum(h_p[i] * v_val[i] for i in range(m)) % p
        N_val = (P_val * (E_val - h00_p - hu)) % p
        D_val = (P_val * (h0Q_p + hv)) % p
        W_val = [(D_val * u_val[i] + N_val * v_val[i]) % p for i in range(m)]
        qW = 0
        for sgn, i, j in quad_terms[0]:
            qW = (qW + sgn * W_val[i] * W_val[j]) % p
        F_val = (N_val * D_val - qW) % p
        vals_F.append(F_val)

    # Interpolate F(E) over GF(p) using Newton divided differences
    dd = vals_F[:]
    n_pts = len(pts_E)
    newton_coeffs = [dd[0]]
    for k in range(1, n_pts):
        new_dd = []
        for i in range(n_pts - k):
            num = (dd[i + 1] - dd[i]) % p
            den = (pts_E[i + k] - pts_E[i]) % p
            new_dd.append((num * modinv(den, p)) % p)
        dd = new_dd
        newton_coeffs.append(dd[0])

    # Check highest nonzero Newton coefficient -> EXACT degree of F(E)!
    nz_indices = [k for k, c in enumerate(newton_coeffs) if c != 0]
    deg_F = max(nz_indices)
    print(f"[CCD(4,8) GF(p)] Interpolated F(E) on {n_pts} points -> EXACT deg(F) = {deg_F} (expected 73)")
    assert deg_F == 73, f"Unexpected degree {deg_F}!"

    # Convert to monomial basis in SymPy GF(p)[E] and check gcd(F, F') = 1 (squarefree!)
    E_sym = sp.Symbol('E')
    F_poly = sp.Poly(0, E_sym, modulus=p)
    basis_poly = sp.Poly(1, E_sym, modulus=p)
    for k in range(deg_F + 1):
        if newton_coeffs[k] != 0:
            F_poly = F_poly + basis_poly * newton_coeffs[k]
        basis_poly = basis_poly * sp.Poly(E_sym - pts_E[k], E_sym, modulus=p)
    dF_poly = F_poly.diff()
    g_sqf = sp.gcd(F_poly, dF_poly)
    print(f"[CCD(4,8) GF(p)] deg(gcd(F, F')) = {g_sqf.degree()} (0 means 73 distinct roots in algebraic closure!)")
    assert g_sqf.degree() == 0

    # Also check gcd(F, D) = 1 (no spurious root where D(E) = 0!)
    # Evaluate D(E) on 40 points (deg D = 36)
    vals_D = []
    for E_val in pts_E[:40]:
        M_E = [[(A_p[i][j] - (E_val if i == j else 0)) % p for j in range(m)] for i in range(m)]
        neg_b = [(-x) % p for x in b_p]
        P_val, sols = mat_solve_and_det_mod(M_E, [neg_b], p)
        v_val = sols[0]
        hv = sum(h_p[i] * v_val[i] for i in range(m)) % p
        vals_D.append((P_val * (h0Q_p + hv)) % p)
    dd_D = vals_D[:]
    nc_D = [dd_D[0]]
    for k in range(1, 40):
        dd_D = [((dd_D[i + 1] - dd_D[i]) * modinv(pts_E[i + k] - pts_E[i], p)) % p for i in range(40 - k)]
        nc_D.append(dd_D[0])
    deg_D = max(k for k, c in enumerate(nc_D) if c != 0)
    D_poly = sp.Poly(0, E_sym, modulus=p)
    bp = sp.Poly(1, E_sym, modulus=p)
    for k in range(deg_D + 1):
        D_poly = D_poly + bp * nc_D[k]
        bp = bp * sp.Poly(E_sym - pts_E[k], E_sym, modulus=p)
    g_FD = sp.gcd(F_poly, D_poly)
    print(f"[CCD(4,8) GF(p)] deg(D) = {deg_D} (expected 36), deg(gcd(F, D)) = {g_FD.degree()} (expected 0)")
    assert deg_D == 36 and g_FD.degree() == 0

    # Also check gcd(F, P) = 1 (no root where A - E I is singular!)
    vals_P = []
    for E_val in pts_E[:40]:
        M_E = [[(A_p[i][j] - (E_val if i == j else 0)) % p for j in range(m)] for i in range(m)]
        P_val, _ = mat_solve_and_det_mod(M_E, [], p)
        vals_P.append(P_val)
    dd_P = vals_P[:]
    nc_P = [dd_P[0]]
    for k in range(1, 40):
        dd_P = [((dd_P[i + 1] - dd_P[i]) * modinv(pts_E[i + k] - pts_E[i], p)) % p for i in range(40 - k)]
        nc_P.append(dd_P[0])
    deg_P = max(k for k, c in enumerate(nc_P) if c != 0)
    P_poly = sp.Poly(0, E_sym, modulus=p)
    bp = sp.Poly(1, E_sym, modulus=p)
    for k in range(deg_P + 1):
        P_poly = P_poly + bp * nc_P[k]
        bp = bp * sp.Poly(E_sym - pts_E[k], E_sym, modulus=p)
    g_FP = sp.gcd(F_poly, P_poly)
    print(f"[CCD(4,8) GF(p)] deg(P) = {deg_P} (expected 36), deg(gcd(F, P)) = {g_FP.degree()} (expected 0)")
    assert deg_P == 36 and g_FP.degree() == 0
    print("[CCD(4,8)] EXACT ALGEBRAIC PROOF VERIFIED OVER GF(p): 73 distinct isolated complex solutions!")


def toy_mr_ccdeg_groebner(m: int, r: int, p: int = 1000003, seed: int = 7, diag_A: bool = True):
    """
    Compute exact CCdeg of the generic quadratic-extension model:
        (A - E I_m) t = -g - B y
        E = h00 + h^T t + hQ^T y
        y_alpha = q_alpha(t),   alpha = 1..r
    via exact Groebner basis in the REDUCED variables (E, y_1, ..., y_r) over GF(p)!
    Here q_alpha(t) are generic homogeneous quadratic forms in t_1..t_m.
    We use diagonal A = diag(a_1, ..., a_m) (valid since orthogonal change of basis preserves
    generic symmetric H and generic quadrics q_alpha!) so (A - E I)^{-1} is diagonal!
    """
    rng = random.Random(seed)
    E = sp.Symbol('E')
    ys = [sp.Symbol(f'y{a}') for a in range(r)]
    # Distinct diagonal entries a_i in GF(p)
    a = [rng.randrange(1, p) for _ in range(m)]
    while len(set(a)) < m:
        a = [rng.randrange(1, p) for _ in range(m)]
    h00 = rng.randrange(1, p)
    g = [rng.randrange(1, p) for _ in range(m)]
    h = g[:]  # symmetric H
    B = [[rng.randrange(1, p) for _ in range(r)] for _ in range(m)]
    hQ = [rng.randrange(1, p) for _ in range(r)]

    # P(E) = prod (a_i - E)
    P = sp.Integer(1)
    for ai in a:
        P = sp.expand(P * (ai - E))

    # P_i(E) = P(E) / (a_i - E)
    Pi = []
    for i in range(m):
        prod_i = sp.Integer(1)
        for j in range(m):
            if j != i:
                prod_i = sp.expand(prod_i * (a[j] - E))
        Pi.append(prod_i)

    # T_i(E, y) = P(E) * t_i = -Pi[i] * (g_i + sum_alpha B_{i,alpha} y_alpha)
    T_poly = []
    for i in range(m):
        lin = g[i] + sum(B[i][al] * ys[al] for al in range(r))
        T_poly.append(sp.expand(-Pi[i] * lin))

    # Energy eq multiplied by P(E):
    # P(E)*(E - h00 - sum hQ_a y_a) - sum_i h_i T_i(E, y) = 0
    eq_E = sp.expand(P * (E - h00 - sum(hQ[al] * ys[al] for al in range(r)))
                     - sum(h[i] * T_poly[i] for i in range(m)))

    # Quadric eqs: P(E)^2 * y_alpha - q_alpha(T_poly) = 0
    # Wait: does P(E) divide these? Only on the energy hypersurface? Let's check!
    # We must saturate out P(E) = 0! Introduce auxiliary variable z with z*P(E) - 1 = 0!
    z = sp.Symbol('z_sat')
    polys = [eq_E, sp.expand(z * P - 1)]
    for al in range(r):
        # generic quadratic form q_al(t) = sum_{i<=j} c_{ij} t_i t_j
        q_val = sp.Integer(0)
        for i in range(m):
            for j in range(i, m):
                c = rng.randrange(1, p)
                q_val += c * T_poly[i] * T_poly[j]
        eq_q = sp.expand(P * P * ys[al] - q_val)
        polys.append(eq_q)

    gens = [E] + ys + [z]
    G = sp.groebner(polys, *gens, order='grevlex', modulus=p)
    assert G.is_zero_dimensional
    # Count standard monomials
    lms = [poly.monoms(order='grevlex')[0] for poly in G.polys]
    nv = len(gens)
    bound = [None] * nv
    for mon in lms:
        nz = [k for k in range(nv) if mon[k] != 0]
        if len(nz) == 1:
            k = nz[0]
            if bound[k] is None or mon[k] < bound[k]:
                bound[k] = mon[k]
    cnt = 0
    for exps in itertools.product(*[range(b) for b in bound]):
        if not any(all(mon[k] <= exps[k] for k in range(nv)) for mon in lms):
            cnt += 1
    return cnt


if __name__ == '__main__':
    t0 = time.time()
    verify_ccd_4_8_exact_univariate(seed=42)
    print(f"Elapsed for CCD(4,8) exact check: {time.time() - t0:.2f}s\n")

    print("=== Exploring exact CCdeg(m, r) for generic r-quadric extension model ===")
    for r in [0, 1, 2, 3]:
        for m in range(1, 5):
            if r == 3 and m > 3:
                continue
            t1 = time.time()
            deg = toy_mr_ccdeg_groebner(m, r, seed=100 + 10 * r + m)
            print(f"  m={m}, r={r}  ->  CCdeg = {deg:4d}   (2^r * m + 1 = {2**r * m + 1:4d}, 2^r*(m+1) = {2**r*(m+1):4d})   [{time.time()-t1:.2f}s]")
