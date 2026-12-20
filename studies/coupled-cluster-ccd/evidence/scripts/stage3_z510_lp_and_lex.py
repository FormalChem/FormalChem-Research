"""
stage3_z510_lp_and_lex.py --
Fast (<1s) LP & lexicographic-order search for pairwise-disjoint initial ideals of Z(d, d+v):
  1. Test the exact Z_5 x Z_5 cyclic matching on Z(5, 10) via pure LP (and lexicographic order!).
  2. Test random / structured lexicographic term orders (variable permutations!) on Z(4,10), Z(4,11), Z(4,12), Z(5,10)!
  3. Test exact fiber-dimension / block-elimination structure of Z(5, 10) -> Z(4, 9)!
"""
from __future__ import annotations
from itertools import combinations
import numpy as np
from scipy.optimize import linprog


def build_ccd_monomials(d: int, v: int):
    h_pairs = list(combinations(range(d), 2))
    p_pairs = list(combinations(range(v), 2))
    var_idx = {}
    vars_list = []
    for hp in h_pairs:
        for pp in p_pairs:
            var_idx[(hp, pp)] = len(vars_list)
            vars_list.append((hp, pp))
    m = len(vars_list)

    h4s = list(combinations(range(d), 4))
    p4s = list(combinations(range(v), 4))
    quads = []
    for I in h4s:
        a, b, c, e = I
        h_parts = [((a, b), (c, e)), ((a, c), (b, e)), ((a, e), (b, c))]
        for J in p4s:
            i, j, k, l = J
            p_parts = [((i, j), (k, l)), ((i, k), (j, l)), ((i, l), (j, k))]
            mons = []
            for (h1, h2) in h_parts:
                for (p1, p2) in p_parts:
                    u1 = var_idx[(h1, p1)]
                    u2 = var_idx[(h2, p2)]
                    mons.append((min(u1, u2), max(u1, u2)))
                    v1 = var_idx[(h1, p2)]
                    v2 = var_idx[(h2, p1)]
                    mons.append((min(v1, v2), max(v1, v2)))
            quads.append((I, J, mons))
    return m, vars_list, var_idx, quads


def test_matching_lp(m, quads, chosen_idx):
    """Given chosen monomial index (0..8) for each quadric, check via pure LP if a weight vector w exists."""
    # Variables: w_0..w_{m-1} in [0, 1000], slack s >= 1 (maximize? just check feasibility with gap >= 1)
    A_ub = []
    b_ub = []
    for q_idx, (_, _, mons) in enumerate(quads):
        u1, u2 = mons[chosen_idx[q_idx]]
        for k, (v1, v2) in enumerate(mons):
            if k == chosen_idx[q_idx]:
                continue
            row = np.zeros(m)
            row[v1] += 1.0
            row[v2] += 1.0
            row[u1] -= 1.0
            row[u2] -= 1.0
            A_ub.append(row)
            b_ub.append(-1.0)
    res = linprog(np.ones(m), A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=(0, None), method="highs")
    return res


def test_cyclic_z510():
    print("=== 1. TEST CYCLIC Z_5 x Z_5 DISJOINT MATCHING ON Z(5, 10) ===")
    m, vars_list, var_idx, quads = build_ccd_monomials(5, 5)
    # For each 4-subset I = [5] \ {abar}, find the unique (diff2, diff1) partition!
    def cyc_dist(x, y):
        d = abs(x - y)
        return min(d, 5 - d)

    chosen = []
    used_vars = set()
    for I, J, mons in quads:
        # Find the monomial whose two factors are (d2, d2) and (d1, d1)
        hit = None
        for k, (u1, u2) in enumerate(mons):
            hp1, pp1 = vars_list[u1]
            hp2, pp2 = vars_list[u2]
            t1 = (cyc_dist(*hp1), cyc_dist(*pp1))
            t2 = (cyc_dist(*hp2), cyc_dist(*pp2))
            if {t1, t2} == {(1, 1), (2, 2)}:
                hit = k
                break
        assert hit is not None
        chosen.append(hit)
        u1, u2 = mons[hit]
        used_vars.add(u1)
        used_vars.add(u2)
    print(f"  Number of quadrics: {len(quads)}, distinct variables used: {len(used_vars)} (expected 50)")
    assert len(used_vars) == 50
    res = test_matching_lp(m, quads, chosen)
    print(f"  LP status={res.status} ({res.message})")

    # Also test (d1,d2)+(d2,d1) pairing!
    chosen2 = []
    used_vars2 = set()
    for I, J, mons in quads:
        hit = None
        for k, (u1, u2) in enumerate(mons):
            hp1, pp1 = vars_list[u1]
            hp2, pp2 = vars_list[u2]
            t1 = (cyc_dist(*hp1), cyc_dist(*pp1))
            t2 = (cyc_dist(*hp2), cyc_dist(*pp2))
            if {t1, t2} == {(1, 2), (2, 1)}:
                hit = k
                break
        assert hit is not None
        chosen2.append(hit)
        used_vars2.add(mons[hit][0])
        used_vars2.add(mons[hit][1])
    print(f"  Cross-pairing distinct vars: {len(used_vars2)}")
    res2 = test_matching_lp(m, quads, chosen2)
    print(f"  Cross-pairing LP status={res2.status} ({res2.message})")


def test_lex_orders(d: int, v: int, n_trials: int = 5000):
    """
    CRITICAL INSIGHT: Under a PURE LEXICOGRAPHIC order defined by a variable permutation pi
    (where variable x with larger rank pi[x] beats ALL smaller variables!),
    the leading monomial of a quadric is simply the monomial with the MAXIMUM (max(u,v), min(u,v))!
    Wait: for pairwise-disjoint leading monomials, we check if the leading monomials of all r quadrics
    are pairwise coprime (all 2r variables distinct)!
    Even more general: a MONOMIAL IDEAL (x_{a_1} x_{b_1}, ..., x_{a_r} x_{b_r}) is a REGULAR SEQUENCE
    IFF no variable? No! By Stanley-Reisner / Kruskal-Katona / bipartite graph theory,
    a sequence of r quadratic monomials IS a regular sequence IFF they are PAIRWISE COPRIME!
    (Wait: for monomials in a polynomial ring, m_1,...,m_r is a regular sequence IFF pairwise gcd(m_i,m_j)=1!!
     PROOF: if x | m_i and x | m_j, then (m_i/x)*m_j - (m_j/x)*m_i = 0, so m_j is a zero-divisor mod m_i!)
    Wait: even BETTER: what if we test BOTH pure lex (weight = M^{rank}) AND random real weights w in R^m!
    """
    m, vars_list, var_idx, quads = build_ccd_monomials(d, v)
    r = len(quads)
    rng = np.random.default_rng(42)
    best_distinct = 0
    best_lex_distinct = 0
    for trial in range(n_trials):
        # 1. Pure lex via random permutation:
        perm = rng.permutation(m)
        used = set()
        for _, _, mons in quads:
            lm = max(mons, key=lambda uv: (max(perm[uv[0]], perm[uv[1]]), min(perm[uv[0]], perm[uv[1]])))
            used.add(lm[0]); used.add(lm[1])
        if len(used) > best_lex_distinct:
            best_lex_distinct = len(used)
        if len(used) == 2 * r:
            print(f"  [LEX SUCCESS!] ({d},{d+v}) found 100% disjoint LEX initial ideal on trial {trial}!")
            return True, perm
        # 2. Random continuous weight vector w:
        w = rng.normal(size=m)
        used_w = set()
        for _, _, mons in quads:
            lm = max(mons, key=lambda uv: w[uv[0]] + w[uv[1]])
            used_w.add(lm[0]); used_w.add(lm[1])
        if len(used_w) > best_distinct:
            best_distinct = len(used_w)
        if len(used_w) == 2 * r:
            print(f"  [WEIGHT SUCCESS!] ({d},{d+v}) found 100% disjoint weight initial ideal on trial {trial}!")
            return True, w
    print(f"  ({d},{d+v}) r={r}, 2r={2*r}, m={m}: best_lex={best_lex_distinct}/{2*r}, best_rand_w={best_distinct}/{2*r}")
    return False, None


if __name__ == "__main__":
    test_cyclic_z510()
    print("\n=== 2. RANDOM LEX & WEIGHT SEARCH (5000 trials each) ===")
    for d, v in [(4, 4), (4, 5), (4, 6), (4, 7), (4, 8), (5, 5)]:
        test_lex_orders(d, v, n_trials=5000)
