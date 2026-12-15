"""
stage3_z511_components.py --
Check whether the 80-dimensional component of Z(5, 11) IS GL(6) . Z(5, 10) (particle_rank <= 5),
or a DISTINCT 80-dim component with particle_rank == 6!
Also check Jacobian rank at generic points of GL(6) . Z(5, 10) and GL(5) . Z(4, 10),
and inspect the singular values of the 6x6 particle contraction and 5x5 hole contraction!
"""
from __future__ import annotations
from itertools import combinations
import numpy as np


def analyze_z511_components():
    d, v = 5, 6
    h2 = list(combinations(range(d), 2))
    p2 = list(combinations(range(v), 2))
    h4 = list(combinations(range(d), 4))
    p4 = list(combinations(range(v), 4))
    idx_h2 = {t: i for i, t in enumerate(h2)}
    idx_p2 = {t: i for i, t in enumerate(p2)}
    m = len(h2) * len(p2)  # 150
    r = len(h4) * len(p4)  # 75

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
            quad_terms.append(terms)

    def eval_q_J(t):
        q = np.zeros(r)
        J = np.zeros((r, m))
        for qi, terms in enumerate(quad_terms):
            for u, w, s in terms:
                q[qi] += s * t[u] * t[w]
                J[qi, u] += s * t[w]
                J[qi, w] += s * t[u]
        return q, J

    def hole_and_particle_ranks(t):
        # T_{a, b, i, j} antisymmetric in (a,b) and (i,j)
        T = np.zeros((d, d, v, v))
        for ih, (a, b) in enumerate(h2):
            for ip, (i, j) in enumerate(p2):
                val = t[ih * 15 + ip]
                T[a, b, i, j] = val; T[b, a, i, j] = -val
                T[a, b, j, i] = -val; T[b, a, j, i] = val
        # Mode-0 unfolding (5 x 180) => hole_rank!
        sv_H = np.linalg.svd(T.reshape(d, -1), compute_uv=False)
        # Mode-2 unfolding (6 x 150) => particle_rank!
        sv_V = np.linalg.svd(np.transpose(T, (2, 0, 1, 3)).reshape(v, -1), compute_uv=False)
        rk_H = int(np.sum(sv_H > 1e-8 * sv_H[0]))
        rk_V = int(np.sum(sv_V > 1e-8 * sv_V[0]))
        return rk_H, rk_V, sv_H, sv_V

    rng = np.random.default_rng(123)
    print("=== 1. 15 RANDOM GAUSS-NEWTON SAMPLES ON Z(5, 11) ===")
    for seed in range(15):
        t = rng.standard_normal(m)
        t /= np.linalg.norm(t)
        for _ in range(45):
            q, J = eval_q_J(t)
            if np.linalg.norm(q) < 1e-13: break
            t += np.linalg.lstsq(J, -q, rcond=1e-10)[0]
        q, J = eval_q_J(t)
        rk_J = int(np.linalg.matrix_rank(J, tol=1e-8))
        rk_H, rk_V, sv_H, sv_V = hole_and_particle_ranks(t)
        print(f"  seed={seed:2d}: ||q||={np.linalg.norm(q):.1e} | rk(J)={rk_J}/75 (dim_T={150-rk_J}) | "
              f"hole_rk={rk_H}/5 (min_sv={sv_H[-1]:.3e}) | part_rk={rk_V}/6 (min_sv={sv_V[-1]:.3e})")

    print("\n=== 2. TEST GENERIC POINT OF GL(6).Z(5,10) (particle_rank == 5, hole_rank == 5) ===")
    # Solve Z(5, 10) inside particle indices {0,1,2,3,4} (setting particle 5 to zero!)
    p5_mask = [ih * 15 + ip for ih in range(10) for ip, pp in enumerate(p2) if 5 not in pp]
    t5 = np.zeros(m)
    x100 = rng.standard_normal(100)
    for _ in range(40):
        t5[:] = 0.0
        t5[p5_mask] = x100
        q, J = eval_q_J(t5)
        # Only the 25 quadrics with 5 not in J are nonzero!
        nz_rows = [qi for qi, (I, J4) in enumerate([(I, J4) for I in h4 for J4 in p4]) if 5 not in J4]
        if np.linalg.norm(q[nz_rows]) < 1e-13: break
        x100 += np.linalg.lstsq(J[np.ix_(nz_rows, p5_mask)], -q[nz_rows], rcond=1e-10)[0]
    t5[:] = 0.0; t5[p5_mask] = x100
    q5, J5 = eval_q_J(t5)
    sv5 = np.linalg.svd(J5, compute_uv=False)
    rk5 = int(np.sum(sv5 > 1e-8 * sv5[0]))
    rk_H5, rk_V5, _, _ = hole_and_particle_ranks(t5)
    print(f"  Generic point of Z(5,10) in Z(5,11): ||q||={np.linalg.norm(q5):.1e} | rk(J)={rk5}/75 (dim_T={150-rk5}) | "
          f"hole_rk={rk_H5}/5, part_rk={rk_V5}/6 | sv[68:75]={np.round(sv5[68:75], 5)}")

    print("\n=== 3. TEST GENERIC POINT OF GL(5).Z(4,10) (hole_rank == 4, particle_rank == 6) ===")
    h4_mask = [ih * 15 + ip for ih, hp in enumerate(h2) if 4 not in hp for ip in range(15)]
    t4 = np.zeros(m)
    x90 = rng.standard_normal(90)
    for _ in range(40):
        t4[:] = 0.0; t4[h4_mask] = x90
        q, J = eval_q_J(t4)
        nz_rows = [qi for qi, (I, J4) in enumerate([(I, J4) for I in h4 for J4 in p4]) if 4 not in I]
        if np.linalg.norm(q[nz_rows]) < 1e-13: break
        x90 += np.linalg.lstsq(J[np.ix_(nz_rows, h4_mask)], -q[nz_rows], rcond=1e-10)[0]
    t4[:] = 0.0; t4[h4_mask] = x90
    q4, J4 = eval_q_J(t4)
    sv4 = np.linalg.svd(J4, compute_uv=False)
    rk4 = int(np.sum(sv4 > 1e-8 * sv4[0]))
    rk_H4, rk_V4, _, _ = hole_and_particle_ranks(t4)
    print(f"  Generic point of Z(4,10) in Z(5,11): ||q||={np.linalg.norm(q4):.1e} | rk(J)={rk4}/75 (dim_T={150-rk4}) | "
          f"hole_rk={rk_H4}/5, part_rk={rk_V4}/6 | sv[69:75]={np.round(sv4[69:75], 5)}")


if __name__ == "__main__":
    analyze_z511_components()
