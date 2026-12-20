"""
stage3_z511_mystery_and_z411_orbit9.py --
1. Verify the 9th GL(7)-orbit of Lambda^3 C^7 (completing all 9 Schouten orbits for Z(4,11)!).
2. Solve the Z(5,11) dimension mystery:
   - At actual points (X, Y) in Z(5,11), check rank(M(X)), rank(J_Z410(X)), rank(J_Z511(X,Y)),
     and check whether the projection Z(5,11) -> Z(4,10) is dominant or hits a proper subvariety,
     OR whether (X, Y) has rank(M(X)) == 55 vs 56!
   - Also check the EXACT algebraic identity behind the 5 syzygies on (X, Y)!
"""
from __future__ import annotations
from itertools import combinations
import numpy as np
from stage3_dual_cokernel_ci import wedge_matrix, perm_sign


def check_9th_orbit_z411():
    print("=== 1. FIND & VERIFY ALL 9 NONZERO GL(7)-ORBITS OF Lambda^3 C^7 ===")
    v = 7
    b3 = list(combinations(range(v), 3))
    idx3 = {t: i for i, t in enumerate(b3)}

    def make_form(terms):
        vec = np.zeros(len(b3))
        for t in terms:
            vec[idx3[tuple(sorted(t))]] += 1.0
        return vec

    def gl_orbit_proj_dim(alpha_vec):
        cols = []
        for p in range(v):
            for q in range(v):
                out = np.zeros(len(b3))
                for k, (a, b, c) in enumerate(b3):
                    val = alpha_vec[k]
                    if abs(val) < 1e-14: continue
                    for pos, x in enumerate((a, b, c)):
                        if x == q:
                            lst = [a, b, c]
                            lst[pos] = p
                            if len(set(lst)) < 3: continue
                            out[idx3[tuple(sorted(lst))]] += val * perm_sign(lst)
                cols.append(out)
        return int(np.linalg.matrix_rank(np.column_stack(cols), tol=1e-9)) - 1

    # Cohen & Helminck (1988) Table 1 — exact 9 nonzero orbits in Lambda^3 C^7:
    # (1) 123 (dim 13, pdim 12)
    # (2) 123 + 145 (dim 20, pdim 19)
    # (3) 123 + 145 + 167 (dim 21, pdim 20)
    # (4) 123 + 456 (dim 26, pdim 25) -- wait: in C^6, dim GL(6) orbit is 20, + 6 for C^6 in C^7 = 26 -> pdim 25
    # (5) 124 + 135 + 236 (in C^6, dim 25, pdim 24)
    # (6) 124 + 135 + 236 + 167? No: 123 + 145 + 246 (in C^7! Check pdim!)
    # (7) 123 + 456 + 147 (dim 31? pdim 30)
    # (8) 123 + 456 + 147 + 257 (dim 34, pdim 33)
    # (9) 123 + 456 + 147 + 257 + 367 (open G2 orbit, dim 35, pdim 34)
    # Let's test candidate 6: (123 + 145 + 246) and (123 + 145 + 267) and (123 + 145 + 246 + 357)
    candidates = [
        ("O1: 012",                         [(0,1,2)]),
        ("O2: 012+034",                     [(0,1,2),(0,3,4)]),
        ("O3: 012+034+056",                 [(0,1,2),(0,3,4),(0,5,6)]),
        ("O4: 013+024+125 (C^6)",           [(0,1,3),(0,2,4),(1,2,5)]),
        ("O5: 012+345 (C^6)",               [(0,1,2),(3,4,5)]),
        ("O6a: 012+034+156 (C^7)",          [(0,1,2),(0,3,4),(1,5,6)]),
        ("O6b: 013+024+125+056 (C^7)",      [(0,1,3),(0,2,4),(1,2,5),(0,5,6)]),
        ("O6c: 012+034+135+256 (C^7)",      [(0,1,2),(0,3,4),(1,3,5),(2,5,6)]),
        ("O7: 012+345+036",                 [(0,1,2),(3,4,5),(0,3,6)]),
        ("O8: 012+345+036+146",             [(0,1,2),(3,4,5),(0,3,6),(1,4,6)]),
        ("O9: 012+345+036+146+256 (open)",  [(0,1,2),(3,4,5),(0,3,6),(1,4,6),(2,5,6)]),
    ]
    for name, terms in candidates:
        vec = make_form(terms)
        pdim = gl_orbit_proj_dim(vec)
        M = wedge_matrix(7, 3, 2, vec)
        rk = int(np.linalg.matrix_rank(M, tol=1e-9))
        ker = 21 - rk
        print(f"  {name:34s} | pdim={pdim:2d} (aff={pdim+1:2d}), rk(a^.)={rk:2d}, ker={ker:2d} | pdim+3*ker+1 = {pdim+3*ker+1:2d} (vs 63)")


def solve_z511_mystery():
    print("\n=== 2. SOLVING THE Z(5, 11) DIMENSION & CORANK MYSTERY ===")
    d, v = 5, 6
    h2 = list(combinations(range(d), 2))
    p2 = list(combinations(range(v), 2))
    h4 = list(combinations(range(d), 4))
    p4 = list(combinations(range(v), 4))
    idx_h2 = {t: i for i, t in enumerate(h2)}
    idx_p2 = {t: i for i, t in enumerate(p2)}
    m = len(h2) * len(p2)  # 150
    r = len(h4) * len(p4)  # 75

    # Split coordinates: X = hole pairs not containing 4 (6 * 15 = 90), Y = hole pairs containing 4 (4 * 15 = 60)
    x_indices = [idx_h2[hp] * 15 + ip for hp in h2 if 4 not in hp for ip in range(15)]
    y_indices = [idx_h2[hp] * 15 + ip for hp in h2 if 4 in hp for ip in range(15)]
    h2_no4 = [hp for hp in h2 if 4 not in hp]
    idx_h2_no4 = {t: i for i, t in enumerate(h2_no4)}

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
                    terms.append((ihA*15+ipA, ihB*15+ipB, s))
                    terms.append((ihA*15+ipB, ihB*15+ipA, s))
            quad_terms.append((I, J, terms))

    def eval_q_J(t):
        q = np.zeros(r)
        J = np.zeros((r, m))
        for qi, (_, _, terms) in enumerate(quad_terms):
            for u, w, s in terms:
                q[qi] += s * t[u] * t[w]
                J[qi, u] += s * t[w]
                J[qi, w] += s * t[u]
        return q, J

    # Notice: J = [[J_X(Z410), 0], [J_X(M(X)Y), M(X)]]!!
    # Rows 0..14 correspond to I = (0,1,2,3) (Z(4,10) quadrics, independent of Y!).
    # Rows 15..74 correspond to 4 in I (60 bilinear equations M(X) Y = 0!).
    rng = np.random.default_rng(42)
    for seed in range(5):
        t = rng.standard_normal(m)
        t /= np.linalg.norm(t)
        for _ in range(40):
            q, J = eval_q_J(t)
            if np.linalg.norm(q) < 1e-13: break
            t += np.linalg.lstsq(J, -q, rcond=1e-10)[0]
        q, J = eval_q_J(t)
        J_z410_X = J[:15, x_indices]     # 15 x 90
        J_z410_Y = J[:15, y_indices]     # 15 x 60 (must be 0!)
        M_X      = J[15:, y_indices]     # 60 x 60 (this IS M(X)!)
        B_XY     = J[15:, x_indices]     # 60 x 90 (d(M(X)Y)/dX)
        assert np.linalg.norm(J_z410_Y) < 1e-12
        rk_J = int(np.linalg.matrix_rank(J, tol=1e-8))
        rk_z410 = int(np.linalg.matrix_rank(J_z410_X, tol=1e-8))
        rk_MX = int(np.linalg.matrix_rank(M_X, tol=1e-8))
        # Check rank of [J_z410_X; B_XY] modulo Im(M_X)!!
        # Wait: by Schur complement / block matrix rank:
        #   rk(J) = rk(M_X) + rk( [J_z410_X; P_{coker(M_X)} B_XY] )!
        # Let U_coker be basis of left kernel of M_X (size (60 - rk_MX) x 60):
        U, S, Vt = np.linalg.svd(M_X)
        U_coker = U[:, rk_MX:]  # 60 x corank(M_X)
        # Check whether U_coker^T @ B_XY is in the row space of J_z410_X!
        projected_B = U_coker.T @ B_XY  # corank(M_X) x 90
        stacked = np.vstack([J_z410_X, projected_B])
        rk_stacked = int(np.linalg.matrix_rank(stacked, tol=1e-8))
        extra_constraints_on_X = rk_stacked - rk_z410
        print(f"  seed={seed}: ||q||={np.linalg.norm(q):.1e} | rk(J)={rk_J}/75 | rk(J_Z410)={rk_z410}/15 | "
              f"rk(M_X)={rk_MX}/60 (corank={60-rk_MX}) | extra_X_constraints={extra_constraints_on_X} | "
              f"check rk_MX+rk_stacked={rk_MX+rk_stacked}")

    # NOW TEST CONVERSE: take a GENERIC X in Z(4,10), find Y in ker(M(X)) (dim 4!),
    # and check the Jacobian rank of (X, Y) on Z(5, 11)!!
    print("\n  --- NOW START FROM GENERIC X IN Z(4,10), PICK Y IN ker(M(X)) (dim 4!), CHECK J AT (X, Y) ---")
    t_base = np.zeros(m)
    x_vec = rng.standard_normal(90)
    for _ in range(30):
        t_tmp = np.zeros(m); t_tmp[x_indices] = x_vec
        q, J = eval_q_J(t_tmp)
        q15 = q[:15]; J15 = J[:15, x_indices]
        if np.linalg.norm(q15) < 1e-13: break
        x_vec += np.linalg.lstsq(J15, -q15, rcond=1e-10)[0]
    t_tmp = np.zeros(m); t_tmp[x_indices] = x_vec
    _, J0 = eval_q_J(t_tmp)
    M_X0 = J0[15:, y_indices]
    U, S, Vt = np.linalg.svd(M_X0)
    rk_MX0 = int(np.sum(S > 1e-8 * S[0]))
    ker_Y = Vt[rk_MX0:, :]  # (60 - rk_MX0) x 60
    print(f"  Generic X in Z(4,10): rk(M_X0) = {rk_MX0}/60, dim ker(M_X0) = {60 - rk_MX0}")
    # Pick random Y in ker(M_X0)!
    y_vec = ker_Y.T @ rng.standard_normal(60 - rk_MX0)
    t_xy = np.zeros(m); t_xy[x_indices] = x_vec; t_xy[y_indices] = y_vec
    q_xy, J_xy = eval_q_J(t_xy)
    sv_xy = np.linalg.svd(J_xy, compute_uv=False)
    rk_xy = int(np.sum(sv_xy > 1e-8 * sv_xy[0]))
    print(f"  At (X, Y) with Y in ker(M_X0): ||q(X,Y)||={np.linalg.norm(q_xy):.2e}, rank(J_Z511)={rk_xy}/75, corank={75-rk_xy}!!")
    print(f"  Smallest 7 singular values of J_Z511 at (X, Y): {np.round(sv_xy[-7:], 5)}")


if __name__ == "__main__":
    check_9th_orbit_z411()
    solve_z511_mystery()
