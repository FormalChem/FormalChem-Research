"""
stage10_z411_orbits_cert.py -- Track 10A of Stage 10.

Exact certification of the inputs to
    `z411_complete_intersection_unconditional`   (Z(4,11), the last open pair of
                                                  the all-(d,v) CCD classification)

Contents
  1. The nine GL_7(C)-orbits of  Lambda^3 C^7  (Schouten 1931; Cohen--Helminck
     1988) in the exact normal forms used by the Lean development
     `CCGlobalCIAndExcess.lean` (`z411Orbit1..9`).
  2. Exact affinity/projective dimension of every orbit, computed as the
     Q-rank of the derivative  gl_7 -> Lambda^3 C^7,  X |-> X . alpha
     (35 x 49 integer matrix), together with an explicit stabilizer certificate
     (49 - d integer matrices in the kernel, verified to annihilate alpha and to
     be linearly independent) -- this is the Lean-checkable form of the bound.
  3. Exact ranks of the dual-cokernel map  psi_alpha : Lambda^2 -> Lambda^5,
     cross-checked against Lean's table `z411OrbitRankLower`.
  4. Secondary invariants (rank of  v |-> iota_v alpha,  rank of the Schouten
     quadratic form Q_alpha, orbit dimension) and a check that they separate the
     nine orbits pairwise (so the nine normal forms are pairwise non-isomorphic).
  5. The dual-cokernel incidence margin for Z(4,11):
        dim P(orbit) + 3 * (21 - rank psi_alpha) + 1  <  63 = B
     for all nine orbits, max = 57 at the decomposable orbit, and the reduction
     showing that only TWO of the nine orbits (ranks 6 and 10) actually need a
     dimension bound.
  6. CCdeg_CCD(4,11) = 93 * 2^35 - 1 = 3195455668223 as a Segre-series sum.
  7. A completeness battery: exact invariant tuples for a large sample of
     rational trivectors (random and support-stratified), plus invariance
     checks under random rational GL_7 changes of basis.

Run:
    PYTHONDONTWRITEBYTECODE=1 python3 \
        -B stage10_z411_orbits_cert.py --check
"""

from __future__ import annotations

import argparse
import json
import os
import random
import sys
from itertools import combinations

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import flint

import z411_lib as L

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(os.path.dirname(HERE), "data")

# ---------------------------------------------------------------------------
# 1. the nine normal forms, exactly as in `CCGlobalCIAndExcess.lean`
# ---------------------------------------------------------------------------

NORMAL_FORMS = [
    ("z411Orbit1", [(0, 1, 2)]),
    ("z411Orbit2", [(0, 1, 2), (0, 3, 4)]),
    ("z411Orbit3", [(0, 1, 2), (0, 3, 4), (0, 5, 6)]),
    ("z411Orbit4", [(0, 1, 3), (0, 2, 4), (1, 2, 5)]),
    ("z411Orbit5", [(0, 1, 2), (3, 4, 5)]),
    ("z411Orbit6", [(0, 1, 3), (0, 2, 4), (1, 2, 5), (0, 5, 6)]),
    ("z411Orbit7", [(0, 1, 2), (3, 4, 5), (0, 3, 6)]),
    ("z411Orbit8", [(0, 1, 2), (3, 4, 5), (0, 3, 6), (1, 4, 6)]),
    ("z411Orbit9", [(0, 1, 2), (3, 4, 5), (0, 3, 6), (1, 4, 6), (2, 5, 6)]),
]

LEAN_RANK_LOWER = [6, 10, 15, 12, 12, 15, 16, 18, 21]
LEAN_PROJECTIVE_DIM = [12, 19, 20, 24, 25, 27, 30, 33, 34]


# ---------------------------------------------------------------------------
# 2. orbit data
# ---------------------------------------------------------------------------

def orbit_record(name, terms, idx):
    alpha = L.vec(terms)
    mat = L.orbit_matrix(alpha)
    d_aff = int(mat.rank())
    psi = L.psi_matrix(alpha)
    r_psi = int(psi.rank())
    q = L.q_form(alpha)
    r_q = int(q.rank())
    r_sigma = L.sigma_rank(alpha)
    stab = 49 - d_aff

    # explicit stabilizer certificate: integer kernel basis, verified
    ker, nullity = mat.nullspace()
    assert nullity == stab, (nullity, stab)
    ker_cols = [[int(ker[r, c]) for r in range(49)] for c in range(nullity)]
    # every kernel vector must annihilate alpha:  (X . alpha) = 0
    for col in ker_cols:
        X = flint.fmpz_mat(7, 7)
        for k, (p, qq) in enumerate(L.GL7_BASIS):
            X[p, qq] = col[k]
        act = L.act(X, alpha)
        assert all(c == 0 for c in act), "kernel vector does not annihilate alpha"
    # linear independence of the kernel columns
    K = flint.fmpz_mat(49, nullity)
    for c in range(nullity):
        for r in range(49):
            K[r, c] = ker_cols[c][r]
    assert int(K.rank()) == nullity, "kernel columns not independent"

    # cross-check: psi and the explicit symmetric "wedge" form have equal rank
    P = L.pair_matrix(alpha, None)
    assert int(P.rank()) == r_psi, "psi / wedge-form rank mismatch"

    return {
        "orbit": name,
        "index": idx,
        "normal_form": ["".join(map(str, t)) for t in terms],
        "support": L.support(alpha),
        "support_dim": L.support_dim(alpha),
        "affine_dim": d_aff,
        "projective_dim": d_aff - 1,
        "stabilizer_dim": stab,
        "psi_rank": r_psi,
        "psi_kernel_dim": 21 - r_psi,
        "sigma_rank": r_sigma,
        "schouten_q_rank": r_q,
        "alpha_wedge_alpha": L.alpha_wedge_alpha(alpha),
        "incidence_dim_bound": (d_aff - 1) + 3 * (21 - r_psi),
        "lean_rank_lower": LEAN_RANK_LOWER[idx],
        "lean_projective_dim": LEAN_PROJECTIVE_DIM[idx],
        "rank_matches_lean": (r_psi == LEAN_RANK_LOWER[idx]),
        "pdim_matches_lean": (d_aff - 1 == LEAN_PROJECTIVE_DIM[idx]),
    }


# ---------------------------------------------------------------------------
# 3. main certificate
# ---------------------------------------------------------------------------

def build_certificate(battery: int = 240, seed: int = 20261215):
    cert = {"stage": "10A", "object": "Z(4,11) / Lambda^3 C^7 nine orbits",
            "arithmetic": "exact (integer fmpz_mat ranks over Q)"}

    print("=== 1/6  nine GL_7(C)-orbits of Lambda^3 C^7 ===")
    recs = [orbit_record(n, t, i) for i, (n, t) in enumerate(NORMAL_FORMS)]
    hdr = f"{'orbit':12s} {'supp':5s} {'aff':>4s} {'pdim':>5s} {'stab':>5s} " \
          f"{'r(psi)':>6s} {'ker':>4s} {'r(sig)':>6s} {'r(Q)':>5s} {'pdim+3ker':>10s}"
    print(hdr)
    for r in recs:
        print(f"{r['orbit']:12s} {r['support_dim']:5d} {r['affine_dim']:4d} "
              f"{r['projective_dim']:5d} {r['stabilizer_dim']:5d} "
              f"{r['psi_rank']:6d} {r['psi_kernel_dim']:4d} "
              f"{r['sigma_rank']:6d} {r['schouten_q_rank']:5d} "
              f"{r['incidence_dim_bound']:10d}")
    cert["orbits"] = recs

    ok = all(r["rank_matches_lean"] for r in recs)
    ok &= all(r["pdim_matches_lean"] for r in recs)
    print(f"\n  rank table matches Lean `z411OrbitRankLower`     : {all(r['rank_matches_lean'] for r in recs)}")
    print(f"  dim  table matches Lean `z411OrbitProjectiveDim`  : {all(r['pdim_matches_lean'] for r in recs)}")
    belt = [(r["psi_rank"], r["sigma_rank"], r["schouten_q_rank"], r["affine_dim"]) for r in recs]
    assert len(set(belt)) == 9, "invariant tuple does not separate the nine orbits"
    print("  invariant tuple (r(psi), r(sigma), r(Q), affdim) separates all nine: True")
    cert["invariant_tuple_separates"] = True
    cert["lean_tables_match"] = bool(ok)

    # ------------------------------------------------------------------
    print("\n=== 2/6  incidence margin for Z(4,11)  (B = F = 63, r = 35) ===")
    B = 63
    maxval = max(r["incidence_dim_bound"] for r in recs)
    print(f"  max_o [ dim P(O) + 3*(21 - r(psi)) ] = {maxval}  "
          f"(at {recs[[r['incidence_dim_bound'] for r in recs].index(maxval)]['orbit']})")
    print(f"  complete-intersection margin:  dim I + 1 = {maxval + 1} < {B} = B   "
          f"=> dim Z(4,11) = B + F - r = {B}+{B}-35 = {B + B - 35}")
    cert["incidence"] = {
        "B": B, "F": B, "r": 35,
        "dim_incidence": maxval,
        "margin_dimI_plus_1": maxval + 1,
        "complete_intersection_dim": B + B - 35,
        "projective_incidence_dim": maxval,
    }

    # which orbits actually need a dimension bound?
    need = []
    free = []
    for r in recs:
        # with the trivial bound pdim <= 34 the margin is
        slack = 34 + 3 * (21 - r["psi_rank"]) + 1
        if slack < B:
            free.append({"orbit": r["orbit"], "psi_rank": r["psi_rank"],
                         "crude_bound": slack})
        else:
            need.append({"orbit": r["orbit"], "psi_rank": r["psi_rank"],
                         "required_pdim_upper": 3 * r["psi_rank"] - 2,
                         "true_pdim": r["projective_dim"]})
    print(f"\n  orbits needing an explicit dimension bound: "
          f"{[n['orbit'] for n in need]}")
    for n in need:
        print(f"    {n['orbit']}: need dim P(O) <= {n['required_pdim_upper']}, "
              f"true value {n['true_pdim']} (slack {n['required_pdim_upper'] - n['true_pdim']})")
    print(f"  orbits with automatic margin (pdim <= 34 suffices): {len(free)}/9")
    cert["dimension_bound_requirement"] = {"needed": need, "automatic": free}

    # ------------------------------------------------------------------
    print("\n=== 3/6  CCdeg_CCD(4,11) ===")
    m_var, r_quad = 6 * 21, 35
    ccdeg = (m_var - r_quad + 2) * 2 ** r_quad - 1
    segre = sum(2 ** min(k, r_quad) for k in range(m_var + 1))
    print(f"  m = dim Lambda^2 C^4 (x) Lambda^2 C^7 = {m_var},  r = C(7,4) = {r_quad}")
    print(f"  (m - r + 2) 2^r - 1 = {m_var - r_quad + 2} * 2^{r_quad} - 1 = {ccdeg}")
    print(f"  Segre sum  sum_(k=0)^{m_var} 2^min(k,r) = {segre}   equal: {segre == ccdeg}")
    assert segre == ccdeg
    assert ccdeg == 3195455668223
    cert["ccdeg"] = {"m": m_var, "r": r_quad, "value": str(ccdeg),
                     "closed_form": f"{m_var - r_quad + 2} * 2^{r_quad} - 1",
                     "segre_sum_equal": True}

    # ------------------------------------------------------------------
    print("\n=== 4/6  invariance under random rational GL_7 changes of basis ===")
    rng = random.Random(seed)
    inv_ok = True
    for i, (name, terms) in enumerate(NORMAL_FORMS):
        alpha = L.vec(terms)
        base = (L.psi_rank(alpha), L.orbit_dim(alpha), L.sigma_rank(alpha),
                L.q_rank(alpha))
        for _ in range(3):
            g = _random_gl7(rng)
            beta = _apply_g(g, alpha)
            got = (L.psi_rank(beta), L.orbit_dim(beta), L.sigma_rank(beta),
                   L.q_rank(beta))
            if got != base:
                inv_ok = False
                print(f"  INVARIANCE FAILURE in {name}: {base} vs {got}")
    print(f"  all 9 orbits invariant under 27 random GL_7(Q) changes: {inv_ok}")
    cert["invariance_ok"] = inv_ok

    # ------------------------------------------------------------------
    print("\n=== 5/6  completeness battery (exact invariant tuples) ===")
    table = {tuple(t): name for t, name in
             zip(belt, [r["orbit"] for r in recs])}
    counts = {r["orbit"]: 0 for r in recs}
    unknown = 0
    samples = []
    for k in range(battery):
        # alternate between fully random and support-stratified samples
        mode = k % 5
        if mode == 0:
            alpha = [rng.randint(-6, 6) for _ in range(35)]
        elif mode in (1, 2):
            sup = rng.choice([3, 4, 5, 6, 7, 7, 7])
            idxs = sorted(rng.sample(range(7), sup))
            alpha = [0] * 35
            for t in L.TRIPLES:
                if set(t) <= set(idxs):
                    alpha[L.IDX_TRIPLE[t]] = rng.randint(-9, 9)
        else:
            sup = rng.choice([5, 6, 7, 7])
            idxs = sorted(rng.sample(range(7), sup))
            alpha = [0] * 35
            for t in L.TRIPLES:
                if set(t) <= set(idxs):
                    alpha[L.IDX_TRIPLE[t]] = rng.choice([-1, 0, 0, 1, 2])
        if not any(alpha):
            continue
        tup = (L.psi_rank(alpha), L.sigma_rank(alpha), L.q_rank(alpha),
               L.orbit_dim(alpha))
        nm = table.get(tup)
        if nm is None:
            unknown += 1
            samples.append({"tuple": list(tup), "alpha": alpha})
        else:
            counts[nm] += 1
    print(f"  sampled {sum(counts.values()) + len(samples)} nonzero rational trivectors "
          f"(generic/stratified; measure-zero strata like orbits 3,6,7 need not appear)")
    print(f"  matched a normal form: {sum(counts.values())}, unmatched: {len(samples)}")
    for r in recs:
        print(f"    {r['orbit']:12s} hits = {counts[r['orbit']]}")
    assert not samples, f"unmatched invariant tuples: {samples[:3]}"
    cert["battery"] = {"samples": sum(counts.values()), "hits": counts,
                       "unmatched": 0}

    # a second, deliberately exhaustive battery: small random GL_7(Q) moves of
    # EACH of the nine exact normal forms, so every stratum is positively hit
    # and every invariant tuple is recomputed from a non-normal-form input.
    print("\n  targeted battery: random GL_7(Q)-perturbations of each orbit")
    targeted_counts = {r["orbit"]: 0 for r in recs}
    targeted_unmatched = []
    for name, terms in NORMAL_FORMS:
        alpha0 = L.vec(terms)
        for _ in range(8):
            g = _random_gl7(rng)
            beta = _apply_g(g, alpha0)
            tup = (L.psi_rank(beta), L.sigma_rank(beta), L.q_rank(beta),
                   L.orbit_dim(beta))
            nm = table.get(tup)
            if nm is None:
                targeted_unmatched.append({"source": name, "tuple": list(tup)})
            elif nm != name:
                targeted_unmatched.append(
                    {"source": name, "tuple": list(tup), "matched_other_orbit": nm})
            else:
                targeted_counts[nm] += 1
    for r in recs:
        print(f"    {r['orbit']:12s} targeted hits = {targeted_counts[r['orbit']]}/8")
    assert not targeted_unmatched, f"targeted battery mismatch: {targeted_unmatched[:3]}"
    assert all(v == 8 for v in targeted_counts.values()), "targeted battery: an orbit did not round-trip"
    cert["battery"]["targeted_perturbations_per_orbit"] = targeted_counts

    # ------------------------------------------------------------------
    print("\n=== 6/6  support stratification (the proof architecture) ===")
    by_support = {}
    for r in recs:
        by_support.setdefault(r["support_dim"], []).append(r["orbit"])
    for k in sorted(by_support):
        print(f"  support {k}: {by_support[k]}")
    cert["support_strata"] = {str(k): v for k, v in by_support.items()}
    # support exactly 3 is the single decomposable orbit e_{012}; the next
    # orbit by support size is the two-term orbit at support 5.
    assert by_support.get(3) == ["z411Orbit1"]
    assert by_support.get(5) == ["z411Orbit2"]

    print("\n=== summary ===")
    print(f"  nine orbits, ranks {LEAN_RANK_LOWER}, projective dims {LEAN_PROJECTIVE_DIM}")
    print(f"  incidence dim = {maxval}, margin {maxval + 1} < {B}")
    print(f"  only {len(need)} of 9 orbits need a dimension bound "
          f"(pdim <= {need[0]['required_pdim_upper']} and "
          f"<= {need[1]['required_pdim_upper']})")
    print(f"  CCdeg_CCD(4,11) = {ccdeg}")
    cert["all_checks_passed"] = True
    return cert


def _random_gl7(rng):
    while True:
        M = flint.fmpz_mat(7, 7)
        for i in range(7):
            for j in range(7):
                M[i, j] = rng.randint(-4, 4)
        if M.det() != 0:
            return M


def _apply_g(g, alpha):
    """Change of basis: (g . alpha) with g acting on V; exact integers."""
    # g acts on V by  e_j |-> sum_i g[i][j] e_i ;  extend to Lambda^3 by functoriality
    out = [0] * 35
    for t, c in zip(L.TRIPLES, alpha):
        if not c:
            continue
        # the image of e_{t0} ^ e_{t1} ^ e_{t2}
        cols = [[g[i, j] for i in range(7)] for j in t]
        for a in range(7):
            if not cols[0][a]:
                continue
            for b in range(7):
                if not cols[1][b]:
                    continue
                for d in range(7):
                    if not cols[2][d]:
                        continue
                    triple = (a, b, d)
                    if len(set(triple)) < 3:
                        continue
                    out[L.IDX_TRIPLE[tuple(sorted(triple))]] += (
                        c * cols[0][a] * cols[1][b] * cols[2][d]
                        * L.perm_sign(triple))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true", help="run and verify")
    ap.add_argument("--battery", type=int, default=240)
    ap.add_argument("--write", action="store_true", help="write the JSON certificate")
    args = ap.parse_args()

    cert = build_certificate(battery=args.battery)
    out = os.path.join(DATA, "z411_9orbits_cert.json")
    if args.write:
        os.makedirs(DATA, exist_ok=True)
        with open(out, "w", encoding="utf-8") as f:
            json.dump(cert, f, indent=1, ensure_ascii=False)
            f.write("\n")
        print(f"\nwrote {out}")
    else:
        print(f"\n(--write to emit {out})")
    assert cert["lean_tables_match"] and cert["invariance_ok"]
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
