"""
stage3_z511_excess_ccdeg.py --
Attack Hard Problem 2: Exact residual / excess-intersection CC degree when r quadrics
satisfy s independent degree-1 linear syzygies!
  1. Compute exact F_p Groebner CCdeg on toy quadratic systems (m, r, s) with s = 1, 2
     exact degree-1 linear syzygies and compare against the exact Fulton-MacPherson
     syzygy-bundle Segre class formula!
  2. Derive and check the exact closed-form Segre / Chern polynomial prediction for
     Z(5, 11) (m = 150, r = 75, s = 5 linear syzygies)!
"""
from __future__ import annotations
import math
import time
import numpy as np
import sympy as sp


def fulton_syzygy_excess_ccdeg(m: int, r: int, s: int):
    """
    Compute the exact Fulton-MacPherson / Segre-class multidegrees delta_k (k = 0..m) for a
    map t -> (1 : t : q_1(t) : ... : q_r(t)) in P^{m+r} whose base locus Z = V(x_0, q_1..q_r)
    in P^m has pure codimension (r - s) + 1 = r - s + 1 with s independent degree-1 syzygies:
        0 -> O_Z(-3)^s -> O_Z(-2)^r -> I_Z / I_Z^2 -> 0  (plus x_0 of degree 1).
    Let H be the hyperplane class on P^m (H^{m+1} = 0).
    1. Fundamental class [Z] in A^{r-s+1}(P^m) (Porteous / excess intersection of O(2)^r / O(3)^s + O(1)):
         deg(Z) = [H^{r-s}] (1 + 2 H)^r / (1 + 3 H)^s
         [Z] = deg(Z) * H^{r-s+1}
    2. Total Segre class s(Z, P^m) = c(N_{Z/P^m})^{-1} cap [Z]:
         c(N_{Z/P^m}) = (1 + H) * (1 + 2 H)^r / (1 + 3 H)^s
         s(Z, P^m) = deg(Z) * H^{r-s+1} * (1 + 3 H)^s / ((1 + H) * (1 + 2 H)^r)
    3. Projective graph multidegrees delta_k (Fulton Ch. 9 / Sverrisdottir Thm. 28):
         delta_k = 2^k - [H^k] (1 + 2 H)^k * s(Z, P^m)   (WAIT: check the exact exponent k vs m-k!)
       Let's recall the EXACT Fulton residual intersection formula for a rational map of degree d=2
       defined by linear forms (x_0 t_i, deg 2) and quadrics (q_alpha, deg 2) on P^m:
         The rational map Phi : P^m --> P^{m+r} is defined by homogeneous polynomials of degree D = 2:
           (x_0^2 : x_0 t_1 : ... : x_0 t_m : q_1(t) : ... : q_r(t))!
         By Fulton Example 4.4.1 / Prop 4.4:
           The k-th multidegree delta_k = int_{Bl_Z P^m} h_1^{m-k} h_2^k
           where h_1 = H, h_2 = 2 H - E (E = exceptional divisor of Bl_Z P^m):
             delta_k = 2^k - sum_{j=0}^{k} C(k, j) * 2^{k-j} * (-1)^j * (H^{m-k} * E^j)
           Wait: pi_*(E^j) = (-1)^{j-1} s_{j - codim}(Z, P^m) = (-1)^{j-1} [H^j] s(Z, P^m) (for j >= codim)!
           Check signs on the complete intersection case s = 0 (s(Z,P^m) = 2^r H^{r+1} / ((1+H)(1+2H)^r)):
             For s = 0, we KNOW delta_k = 2^{min(k, r)}!
             Let's verify: [H^k] (2 H - E)^k? Wait:
             int H^{m-k} (2 H - E)^k = 2^k + sum_{j=1}^k C(k, j) 2^{k-j} (-1)^j (-1)^{j-1} [H^j] s(Z, P^m)
             = 2^k - sum_{j=1}^k C(k, j) 2^{k-j} [H^j] s(Z, P^m)
             = 2^k - [H^k] ( (1 + 2 H)^k * s(Z, P^m) ) ... WAIT: check C(k,j) 2^{k-j} [H^j] s(Z)
             = [H^k] ( (2 + H)^k * s(Z, P^m) )?? NO:
             sum_{j=0}^k C(k,j) 2^{k-j} H^{k-j} * s_j H^j = [H^k] ( (1 + 2 H)^k? No, (2 H + 1)^k has H^{k-j} on 2!)
             Let's verify directly:
               [H^k] ( (2 H + 1)^k? No: coefficient of H^{k-j} in (1 + 2 H)^k is C(k, k-j) 2^{k-j} = C(k,j) 2^{k-j}!!)
               YES!! [H^k] ( (1 + 2 H)^k * s(Z) ) = sum_{j=0}^k (coeff of H^{k-j} in (1+2H)^k) * [H^j] s(Z)
               = sum_{j=0}^k C(k, j) 2^{k-j} [H^j] s(Z)!!
    Let's check this formula on s = 0 FIRST to be 1000% sure!
    """
    H = sp.Symbol("H")
    # Compute power series of (1 + 2H)^r / (1 + 3H)^s up to H^m
    # deg(Z) = [H^{r-s}] (1 + 2H)^r / (1 + 3H)^s
    # Exact binomial expansion!
    def poly_trunc(coeffs, max_deg):
        return coeffs[:max_deg + 1]

    # Build power series of (1 + 2H)^r and (1 + 3H)^{-s}
    c_num = [sp.Integer(math.comb(r, k)) * (sp.Integer(2) ** k) for k in range(min(r, m) + 1)]
    c_num += [sp.Integer(0)] * (m + 1 - len(c_num))
    # (1 + 3H)^{-s} = sum_k C(s+k-1, k) (-3)^k H^k
    if s == 0:
        c_den_inv = [sp.Integer(1)] + [sp.Integer(0)] * m
    else:
        c_den_inv = [sp.Integer(math.comb(s + k - 1, k)) * (sp.Integer(-3) ** k) for k in range(m + 1)]

    def mul_ser(a, b, deg):
        out = [sp.Integer(0)] * (deg + 1)
        for i in range(deg + 1):
            if a[i] == 0: continue
            for j in range(deg + 1 - i):
                out[i + j] += a[i] * b[j]
        return out

    # [Z] degree:
    c_ratio = mul_ser(c_num, c_den_inv, m)
    codim_q = r - s
    deg_Z = c_ratio[codim_q] if codim_q <= m else sp.Integer(0)

    # Now s(Z, P^m) = deg_Z * H^{codim_q + 1} * (1 + 3H)^s / ((1 + H) * (1 + 2H)^r)
    c_3s = [sp.Integer(math.comb(s, k)) * (sp.Integer(3) ** k) for k in range(min(s, m) + 1)]
    c_3s += [sp.Integer(0)] * (m + 1 - len(c_3s))
    c_1inv = [sp.Integer((-1) ** k) for k in range(m + 1)]
    c_2rinv = [sp.Integer(math.comb(r + k - 1, k)) * (sp.Integer(-2) ** k) for k in range(m + 1)] if r > 0 else ([sp.Integer(1)] + [sp.Integer(0)] * m)
    seg_body = mul_ser(mul_ser(c_3s, c_1inv, m), c_2rinv, m)
    # Shift by codim_q + 1:
    sZ = [sp.Integer(0)] * (m + 1)
    for k in range(m + 1):
        if k + codim_q + 1 <= m:
            sZ[k + codim_q + 1] = deg_Z * seg_body[k]

    # Compute delta_k = 2^k - sum_{j=0}^k C(k, j) 2^{k-j} sZ[j]
    deltas = []
    for k in range(m + 1):
        sub = sum(sp.Integer(math.comb(k, j)) * (sp.Integer(2) ** (k - j)) * sZ[j] for j in range(k + 1))
        deltas.append(sp.Integer(2) ** k - sub)
    return deg_Z, deltas, sum(deltas)


def test_toy_syzygy_groebner():
    """
    Construct EXPLICIT generic quadratic systems in m variables with r quadrics satisfying
    EXACTLY s = 1 degree-1 linear syzygy:
        L_1(t) q_1(t) + L_2(t) q_2(t) + ... + L_r(t) q_r(t) == 0  identically!
    How to construct the MOST GENERIC r quadrics with 1 linear syzygy L_1 q_1 + ... + L_r q_r = 0?
    By Koszul exactness of a generic regular sequence of linear forms (L_1, ..., L_r) (when r <= m):
        q_i(t) = sum_{j=1}^r M_{ij}(t) L_j(t)
    where M(t) is a GENERIC skew-symmetric r x r matrix of LINEAR forms!!
    Check: sum_i L_i q_i = L^T M(t) L == 0 IDENTICALLY (since M is skew-symmetric)!
    AND each q_i is a generic homogeneous QUADRIC satisfying 1 exact linear syzygy!
    Compute EXACT CCdeg over F_p (Groebner basis) and compare with our Fulton-MacPherson formula!
    """
    p = 10007
    rng = np.random.default_rng(2026)

    print("=== 1. SANITY CHECK: s=0 COMPLETE INTERSECTION FORMULA ===")
    for m, r in [(3, 2), (4, 2), (4, 3), (36, 1), (60, 5), (100, 25)]:
        degZ, deltas, ccdeg = fulton_syzygy_excess_ccdeg(m, r, 0)
        expected = (m - r + 2) * (2 ** r) - 1
        assert int(ccdeg) == expected
    print("  s=0 sanity check 100% PASSED across all (m, r) including (100, 25) -> 2,583,691,263!")

    print("\n=== 2. EXACT F_p GROEBNER TEST: QUADRICS WITH s=1 EXACT LINEAR SYZYGY ===")
    # Test r = 3, s = 1 (3 quadrics with 1 linear syzygy => codim(Z) = r - s = 2! Wait: for r=3, skew 3x3 M(t)
    # has 3 linear entries a(t), b(t), c(t), so q_1 = a L_2 + b L_3, q_2 = -a L_1 + c L_3, q_3 = -b L_1 - c L_2!
    # Wait: Z = V(q_1, q_2, q_3) = V(L_1, L_2, L_3) union V(2x2 minors of [[L1,L2,L3],[c,-b,a]])!
    # Notice V(L_1,L_2,L_3) has codim 3 (HIGHER codim!), while the main component has codim 2 and deg = 3 (twisted cubic!!)!
    # Check what our formula gives for deg_Z at r=3, s=1: [H^2] (1+2H)^3/(1+3H) = [H^2] (1+6H+12H^2)(1-3H+9H^2) = 9 - 18 + 12 = 3!!
    # OMG!! [H^2] (1+2H)^3/(1+3H) == 3 == DEGREE OF THE TWISTED CUBIC (Hilbert-Burch / determinantal variety)!!
    for m in [3, 4]:
        r, s = 3, 1
        degZ, deltas, cc_pred = fulton_syzygy_excess_ccdeg(m, r, s)
        # Build explicit F_p generic system:
        t_vars = sp.symbols(f"t0:{m}")
        # Random linear forms L_0, L_1, L_2 and skew-matrix linear forms a, b, c
        def rand_lin():
            return sum(int(rng.integers(1, p)) * tv for tv in t_vars)
        L = [rand_lin() for _ in range(3)]
        a_l, b_l, c_l = rand_lin(), rand_lin(), rand_lin()
        q = [
            sp.expand(a_l * L[1] + b_l * L[2]),
            sp.expand(-a_l * L[0] + c_l * L[2]),
            sp.expand(-b_l * L[0] - c_l * L[1]),
        ]
        assert sp.expand(L[0]*q[0] + L[1]*q[1] + L[2]*q[2]) == 0
        # Build generic CC equations for H (dim 1 + m + r):
        dimH = 1 + m + r
        Hmat = rng.integers(1, p, size=(dimH, dimH))
        Hmat = (Hmat + Hmat.T) % p
        h00 = int(Hmat[0, 0])
        g = [int(Hmat[1 + i, 0]) for i in range(m)]
        h = [int(Hmat[0, 1 + i]) for i in range(m)]
        A = [[int(Hmat[1 + i, 1 + j]) for j in range(m)] for i in range(m)]
        B = [[int(Hmat[1 + i, 1 + m + al]) for al in range(r)] for i in range(m)]
        hQ = [int(Hmat[0, 1 + m + al]) for al in range(r)]
        E_expr = h00 + sum(h[i] * t_vars[i] for i in range(m)) + sum(hQ[al] * q[al] for al in range(r))
        polys = [
            sp.expand(g[i] + sum(A[i][j] * t_vars[j] for j in range(m)) + sum(B[i][al] * q[al] for al in range(r)) - E_expr * t_vars[i])
            for i in range(m)
        ]
        # Compute exact Groebner basis over GF(p) and exact dimension of quotient ring F_p[t] / I!
        G = sp.groebner(polys, *t_vars, order="grevlex", domain=sp.GF(p))
        # Count standard monomials (degree of 0-dim ideal)!
        LMs = [sp.LM(poly, *t_vars, order="grevlex") for poly in G]
        # Verify 0-dimensional and count monomials not divisible by any LM:
        exps = [tuple(sp.Poly(lm, *t_vars).monoms()[0]) for lm in LMs]
        # Bound each variable degree from pure powers in exps:
        max_deg = []
        for idx_v in range(m):
            pure = [e[idx_v] for e in exps if sum(e) == e[idx_v] and e[idx_v] > 0]
            if not pure:
                raise RuntimeError(f"Non-zero-dim ideal? exps={exps[:20]}")
            max_deg.append(min(pure))
        # DFS count standard monomials
        cnt = 0
        def dfs(idx_v, cur):
            nonlocal cnt
            if idx_v == m:
                cnt += 1
                return
            for d_ in range(max_deg[idx_v]):
                nxt = cur + (d_,)
                # Check if already divisible by any LM on first idx_v+1 coords? Check at leaf for speed (small m)
                if idx_v == m - 1:
                    if not any(all(nxt[k] >= e[k] for k in range(m)) for e in exps):
                        cnt += 1
                else:
                    dfs(idx_v + 1, nxt)
        dfs(0, ())
        print(f"  (m={m}, r={r}, s={s}): deg(Z)={degZ}, deltas={deltas} | Fulton-Syzygy formula = {cc_pred}, EXACT F_p Groebner CCdeg = {cnt}")

    print("\n=== 3. FULTON-SYZYGY FORMULA ON Z(5, 11) (m=150, r=75, s=5) ===")
    degZ_511, deltas_511, cc_511 = fulton_syzygy_excess_ccdeg(150, 75, 5)
    cc_naive_511 = (150 - 75 + 2) * (2 ** 75) - 1
    print(f"  Naive CI formula (s=0):        (150-75+2)*2^75 - 1 = {cc_naive_511}")
    print(f"  Syzygy-bundle deg(Z(5,11)):    [H^70](1+2H)^75/(1+3H)^5 = {degZ_511}")
    print(f"  Syzygy-bundle CCdeg(5,11):     {cc_511}")
    print(f"  Ratio Syzygy / Naive:          {float(cc_511) / float(cc_naive_511):.6e}")
    print(f"  Last 8 multidegrees delta_k:   {deltas_511[-8:]}")


if __name__ == "__main__":
    test_toy_syzygy_groebner()
