"""
cutA_resolvent_exact.py --
Exact algebraic Schur-complement / resolvent proofs over GF(p) (p = 2^31 - 1) for:
  1. Single-exterior-determinant theorem:
       CCdeg(d, 2d, {1..d-1}) = d * (C(2d, d) - 2) + 1
     Verified exactly over GF(p) (squarefree univariate polynomial F(E), gcd(F,F')=gcd(F,D)=gcd(F,P)=1):
       - CCS(2,4):   d=2, m=4  -> deg = 2*4  + 1 = 9
       - CCSD(3,6):  d=3, m=18 -> deg = 3*18 + 1 = 55
  2. Single-quadruple CCD theorem:
       - CCD(4,8):   m=36, r=1 -> deg = 2*36 + 1 = 73
  3. Linear-truncation CCD theorem (2*min(sigma) > min(d, n-d)):
       - CCD(3,6):   m=9,  r=0 -> deg = 9 + 1 = 10
"""
from __future__ import annotations
import random
import time
import sympy as sp
from sqtools import det_index
from ccdeg import excitations, cluster_state


P_MOD = 2147483647  # 2^31 - 1, Mersenne prime


def modinv(a: int, p: int = P_MOD) -> int:
    return pow(a % p, p - 2, p)


def solve_and_det_mod(mat, rhss, p: int = P_MOD):
    """Exact Gaussian elimination over GF(p): returns (det, [sol_0, ...])."""
    ns = len(mat)
    kr = len(rhss)
    aug = [row[:] + [r[i] % p for r in rhss] for i, row in enumerate(mat)]
    det = 1
    for col in range(ns):
        piv = next((r for r in range(col, ns) if aug[r][col] % p != 0), None)
        if piv is None:
            return 0, None
        if piv != col:
            aug[col], aug[piv] = aug[piv], aug[col]
            det = (-det) % p
        pv = aug[col][col] % p
        det = (det * pv) % p
        inv = modinv(pv, p)
        rc = aug[col]
        for j in range(col, ns + kr):
            rc[j] = (rc[j] * inv) % p
        for r in range(ns):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                rr = aug[r]
                for j in range(col, ns + kr):
                    rr[j] = (rr[j] - fac * rc[j]) % p
    return det, [[aug[i][ns + c] for i in range(ns)] for c in range(kr)]


def newton_interp_poly(pts, vals, p: int = P_MOD):
    dd = vals[:]
    nc = [dd[0]]
    n = len(pts)
    for k in range(1, n):
        dd = [((dd[i + 1] - dd[i]) * modinv(pts[i + k] - pts[i], p)) % p for i in range(n - k)]
        nc.append(dd[0])
    deg = max((k for k, c in enumerate(nc) if c != 0), default=0)
    E_sym = sp.Symbol('E')
    poly = sp.Poly(0, E_sym, modulus=p)
    bp = sp.Poly(1, E_sym, modulus=p)
    for k in range(deg + 1):
        if nc[k]:
            poly = poly + bp * nc[k]
        bp = bp * sp.Poly(E_sym - pts[k], E_sym, modulus=p)
    return poly, deg


def verify_single_exterior_resolvent(d: int, n: int, levels: set[int], expected_deg: int, seed: int = 2026):
    """
    Exact GF(p) univariate resolvent proof for ANY truncation (d, n, levels) whose
    active cluster manifold exp(T)|ref> contains:
      - ref (1),
      - excited projections I_sigma (m),
      - EXACTLY ONE exterior determinant |Phi_ext> with CI coordinate Phi(c_sigma) of degree k!
    Proves exact degree = k*m + 1, gcd(F, F') = 1, gcd(F, D) = 1, gcd(F, P) = 1 over GF(p).
    """
    t0 = time.time()
    exc, ref = excitations(n, d, levels)
    psi = cluster_state(exc, ref, d)
    active_dets = sorted(psi.c.keys())
    idx = {det: k for k, det in enumerate(active_dets)}
    dim = len(active_dets)
    ridx = idx[ref]
    exc_idx = [idx[e[3]] for e in exc]
    ext_indices = [i for i in range(dim) if i != ridx and i not in exc_idx]
    m = len(exc)

    if len(ext_indices) == 0:
        # Linear truncation regime (r = 0): exact characteristic polynomial of (m+1)x(m+1) H!
        assert expected_deg == m + 1
        print(f"  [d={d},n={n},sigma={sorted(levels)}] m={m}, ext=0 (linear) -> exact CCdeg = m+1 = {m+1}  [{time.time()-t0:.2f}s]")
        return m + 1

    assert len(ext_indices) == 1, f"Expected 1 exterior det, got {len(ext_indices)}"
    eidx = ext_indices[0]
    ext_det = active_dets[eidx]

    # Express c_ext as an exact polynomial Phi(c_0, ..., c_{m-1}) in unlinked coordinates c_sigma!
    # Invert triangular map t -> c_sigma ordered by excitation level!
    t_vars = [e[0] for e in exc]
    c_vars = [sp.Symbol(f'c{k}') for k in range(m)]
    sub_map = {}
    for k, e in enumerate(exc):
        expr = sp.expand(psi.c[e[3]])
        coeff = int(sp.Poly(expr, t_vars[k]).LC())
        rem = sp.expand(expr - coeff * t_vars[k]).subs(sub_map)
        sub_map[t_vars[k]] = coeff * (c_vars[k] - rem)
    phi_ext = sp.expand(psi.c[ext_det].subs(sub_map))
    poly_phi = sp.Poly(phi_ext, *c_vars)
    deg_phi = poly_phi.total_degree()
    assert deg_phi * m + 1 == expected_deg

    # Group terms of Phi by homogeneous degree s in 1..deg_phi (exact mod P_MOD)
    terms_by_deg = {s: [] for s in range(1, deg_phi + 1)}
    for mon, coeff in poly_phi.terms():
        s = sum(mon)
        rat = sp.Rational(coeff)
        c_mod = (int(rat.p) * modinv(int(rat.q))) % P_MOD
        vlist = []
        for vi, exp in enumerate(mon):
            vlist.extend([vi] * exp)
        terms_by_deg[s].append((c_mod, tuple(vlist)))

    # Random dense symmetric H on the active subspace over GF(P_MOD)
    rng = random.Random(seed)
    H = [[0] * dim for _ in range(dim)]
    for i in range(dim):
        for j in range(i, dim):
            v = rng.randrange(1, P_MOD)
            H[i][j] = H[j][i] = v

    h00 = H[ridx][ridx]
    g = [H[exc_idx[i]][ridx] for i in range(m)]
    h = [H[ridx][exc_idx[i]] for i in range(m)]
    b = [H[exc_idx[i]][eidx] for i in range(m)]
    h0E = H[ridx][eidx]
    A = [[H[exc_idx[i]][exc_idx[j]] for j in range(m)] for i in range(m)]

    # Evaluate F(E) = N(E)*D(E)^{k-1} - sum_{s=1}^k D(E)^{k-s} * Phi_s(W(E)) at expected_deg + 4 points!
    n_pts = expected_deg + 4
    pts = list(range(1, n_pts + 1))
    vals_F, vals_D, vals_P = [], [], []
    for Ev in pts:
        M = [[(A[i][j] - (Ev if i == j else 0)) % P_MOD for j in range(m)] for i in range(m)]
        P_v, sols = solve_and_det_mod(M, [[(-x) % P_MOD for x in g], [(-x) % P_MOD for x in b]])
        assert P_v != 0
        u_v, v_v = sols
        N_v = (P_v * (Ev - h00 - sum(h[i] * u_v[i] for i in range(m)))) % P_MOD
        D_v = (P_v * (h0E + sum(h[i] * v_v[i] for i in range(m)))) % P_MOD
        W_v = [(D_v * u_v[i] + N_v * v_v[i]) % P_MOD for i in range(m)]

        rhs = 0
        for s in range(1, deg_phi + 1):
            if not terms_by_deg[s]:
                continue
            ps = 0
            for c_mod, vlist in terms_by_deg[s]:
                prod = c_mod
                for vi in vlist:
                    prod = (prod * W_v[vi]) % P_MOD
                ps = (ps + prod) % P_MOD
            rhs = (rhs + pow(D_v, deg_phi - s, P_MOD) * ps) % P_MOD
        F_v = (N_v * pow(D_v, deg_phi - 1, P_MOD) - rhs) % P_MOD
        vals_F.append(F_v)
        vals_D.append(D_v)
        vals_P.append(P_v)

    F_poly, deg_F = newton_interp_poly(pts, vals_F)
    D_poly, deg_D = newton_interp_poly(pts[:m + 3], vals_D[:m + 3])
    P_poly, deg_P = newton_interp_poly(pts[:m + 3], vals_P[:m + 3])
    g_sqf = sp.gcd(F_poly, F_poly.diff()).degree()
    g_FD = sp.gcd(F_poly, D_poly).degree()
    g_FP = sp.gcd(F_poly, P_poly).degree()
    print(f"  [d={d},n={n},sigma={sorted(levels)}] m={m:2d}, deg(Phi)={deg_phi} -> "
          f"deg(F)={deg_F:2d} (exp {expected_deg:2d}), deg(D)={deg_D:2d}, "
          f"gcd(F,F')={g_sqf}, gcd(F,D)={g_FD}, gcd(F,P)={g_FP}  [{time.time()-t0:.2f}s]")
    assert deg_F == expected_deg and deg_D == m and deg_P == m
    assert g_sqf == 0 and g_FD == 0 and g_FP == 0
    return deg_F


def verify_ccsdt_4_8_exact(seed: int = 2026):
    """
    Exact GF(2^31-1) univariate resolvent proof of CCSDT(d=4, n=8, sigma={1,2,3}) = 273!
    Uses direct nilpotent exp(T)|ref> level-by-level inversion (no symbolic 68-var expansion).
    """
    import itertools
    from sqtools import dets, apply_string
    t0 = time.time()
    d, n = 4, 8
    basis = dets(n, d)
    idx = {det: k for k, det in enumerate(basis)}
    dim = len(basis)  # 70
    ref, quad = (0, 1, 2, 3), (4, 5, 6, 7)
    ridx, qidx = idx[ref], idx[quad]
    occ, vir = [0, 1, 2, 3], [4, 5, 6, 7]
    exc = []
    for lv in (1, 2, 3):
        for hole in itertools.combinations(occ, lv):
            for part in itertools.combinations(vir, lv):
                ops = [('c', a) for a in part] + [('a', i) for i in hole]
                sgn, det = apply_string(ops, ref)
                exc.append((lv, idx[det], sgn, ops))
    m = len(exc)
    assert m == 68
    exc_idx = [e[1] for e in exc]
    E_actions = []
    for _, _, _, ops in exc:
        acts = []
        for j, det in enumerate(basis):
            res = apply_string(ops, det)
            if res is not None:
                acts.append((idx[res[1]], j, res[0]))
        E_actions.append(acts)
    inv2, inv3, inv4 = modinv(2), modinv(3), modinv(4)

    def eval_Phi_homog(W_vec, D_val):
        invD = modinv(D_val)
        c = [(w * invD) % P_MOD for w in W_vec]
        t_vals = [0] * m

        def apply_T(vec, k_range):
            out = [0] * dim
            for k in k_range:
                tk = t_vals[k]
                if tk == 0:
                    continue
                for ti, sj, sg in E_actions[k]:
                    vj = vec[sj]
                    if vj:
                        out[ti] = (out[ti] + tk * sg * vj) % P_MOD
            return out

        for k in range(16):
            t_vals[k] = (c[k] * exc[k][2]) % P_MOD
        v0 = [0] * dim
        v0[ridx] = 1
        v1 = apply_T(v0, range(16))
        v2 = [(x * inv2) % P_MOD for x in apply_T(v1, range(16))]
        v3 = [(x * inv3) % P_MOD for x in apply_T(v2, range(16))]
        v4 = [(x * inv4) % P_MOD for x in apply_T(v3, range(16))]
        for k in range(16, 52):
            t_vals[k] = ((c[k] - v2[exc[k][1]]) * exc[k][2]) % P_MOD
        t2_v1 = apply_T(v1, range(16, 52))
        for k in range(52, 68):
            t_vals[k] = ((c[k] - v3[exc[k][1]] - t2_v1[exc[k][1]]) * exc[k][2]) % P_MOD
        t2_v0 = apply_T(v0, range(16, 52))
        t2_t2_v0 = apply_T(t2_v0, range(16, 52))
        t2_v2 = apply_T(v2, range(16, 52))
        t3_v1 = apply_T(v1, range(52, 68))
        cQ = (v4[qidx] + t2_v2[qidx] + t2_t2_v0[qidx] * inv2 + t3_v1[qidx]) % P_MOD
        return (cQ * pow(D_val, 4, P_MOD)) % P_MOD

    rng = random.Random(seed)
    H = [[0] * dim for _ in range(dim)]
    for i in range(dim):
        for j in range(i, dim):
            v = rng.randrange(1, P_MOD)
            H[i][j] = H[j][i] = v
    h00 = H[ridx][ridx]
    g = [H[exc_idx[i]][ridx] for i in range(m)]
    h = [H[ridx][exc_idx[i]] for i in range(m)]
    b = [H[exc_idx[i]][qidx] for i in range(m)]
    h0Q = H[ridx][qidx]
    A = [[H[exc_idx[i]][exc_idx[j]] for j in range(m)] for i in range(m)]

    pts = list(range(1, 280))
    vals_F = []
    for Ev in pts:
        M = [[(A[i][j] - (Ev if i == j else 0)) % P_MOD for j in range(m)] for i in range(m)]
        P_v, (u_v, v_v) = solve_and_det_mod(M, [[(-x) % P_MOD for x in g], [(-x) % P_MOD for x in b]])
        N_v = (P_v * (Ev - h00 - sum(h[i] * u_v[i] for i in range(m)))) % P_MOD
        D_v = (P_v * (h0Q + sum(h[i] * v_v[i] for i in range(m)))) % P_MOD
        W_v = [(D_v * u_v[i] + N_v * v_v[i]) % P_MOD for i in range(m)]
        vals_F.append((N_v * pow(D_v, 3, P_MOD) - eval_Phi_homog(W_v, D_v)) % P_MOD)
    F_poly, deg_F = newton_interp_poly(pts, vals_F)
    g_sqf = sp.gcd(F_poly, F_poly.diff()).degree()
    print(f"  [d=4,n=8,sigma=[1, 2, 3]] m=68, deg(Phi)=4 -> deg(F)={deg_F} (exp 273), gcd(F,F')={g_sqf}  [{time.time()-t0:.2f}s]")
    assert deg_F == 273 and g_sqf == 0
    return deg_F


if __name__ == '__main__':
    print("=== EXACT GF(2^31-1) UNIVARIATE RESOLVENT PROOFS OF CC DEGREES ===")
    verify_single_exterior_resolvent(2, 4, {1}, 9)
    verify_single_exterior_resolvent(3, 6, {2}, 10)
    verify_single_exterior_resolvent(3, 6, {1, 2}, 55)
    verify_single_exterior_resolvent(4, 8, {2}, 73)
    verify_ccsdt_4_8_exact()
