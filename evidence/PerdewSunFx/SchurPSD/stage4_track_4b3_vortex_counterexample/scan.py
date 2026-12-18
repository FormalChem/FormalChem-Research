"""WP-4B-3 targeted counterexample scan for the Perdew--Sun exchange bound.

Three families (STAGE4_PLAN.md Sec 3.2 WP-4B-3):

  F1 genuinely complex 3D vortex orbitals  (x +- i y)^|m| exp(-a r^2), m=1,2,3,
     toroidal vortex superpositions, multi-centre complex combinations with
     broken time-reversal symmetry; gauge-invariant ring-invariant screen.
  F2 multi-centre p, d Cartesian Gaussians, N in {4,8,12,16,20,24,32}, cubic /
     tetrahedral / octahedral / chain / core-halo / asymmetric geometries,
     projections (n=0/1) and general contractions (0<=n<=1).
  F3 N=8 Lane--Emden post-contact overlap: 8 Gaussian-fitted droplet orbitals on
     a cube, Loewdin-orthonormalised, scanned over L/R from contact downward.

Each state's ratio X/I is screened here with the analytic exchange and a Becke
denominator; raw float exceedances (ratio >= C_PS or cube_test > 0) are recorded
verbatim.  verify_gate.py rebuilds every retained state and applies the
independent cross-checks and tri-state verdict.  This script never emits a
counterexample verdict by itself.
"""
from __future__ import annotations

import argparse
import math
import time
from pathlib import Path

import numpy as np

import b3core as core
import b3states as st

OUT = Path(__file__).resolve().parent
PI = math.pi
# Screening grid for the scan; the verification gate re-evaluates every retained
# state with two independent fine Becke partitions, so this only needs to rank
# states reliably (sub-1e-3 level).
MOMENT_ORDER = (40, 18, 36)
MOMENT_POWER = 10.0


def vortex_primitives(m):
    """Cartesian (power, coeff) expansion of (x + i y)^m (real s factor for m=0)."""
    terms = {}
    for t in range(m + 1):
        # (x+iy)^m = sum_t C(m,t) x^{m-t} (i y)^t
        c = math.comb(m, t) * (1j ** t)
        key = (m - t, t, 0)
        terms[key] = terms.get(key, 0j) + c
    return terms


def make_vortex_state(centres_coeffs, alpha, label, params, geometry):
    """Build a complex orbital that is a linear combination of vortex blocks.

    ``centres_coeffs`` is a list of ``(centre, m, weight)`` describing vortex
    factors (x+iy)^m placed at ``centre`` with complex ``weight``; the resulting
    single occupied orbital is normalised to tr(gamma)=1.
    """
    prim_centres, prim_exps, prim_pows = [], [], []
    coeffs = []
    for (centre, m, weight) in centres_coeffs:
        for (pw, c) in vortex_primitives(m).items():
            prim_centres.append(centre)
            prim_exps.append(alpha)
            prim_pows.append(list(pw))
            coeffs.append(weight * c)
    coeffs = np.asarray(coeffs, dtype=complex)
    basis = core.CGBasis(prim_centres, prim_exps, prim_pows)
    S = basis.S
    nrm = float(np.real(coeffs.conj() @ S @ coeffs))
    if nrm <= 0:
        raise ValueError("non-positive norm")
    c = (coeffs / math.sqrt(nrm)).reshape(-1, 1)
    return st.State(prim_centres, prim_exps, prim_pows, orb_coeff=c,
                    occ=np.array([1.0]), label=label, params=params, geometry=geometry)


def eval_state(state):
    X = state.exchange()
    rho_fn = lambda pts: state.basis.density_orbital(state.orb_coeff, state.occ, pts)
    I = core.beck_moment(state.basis, None, MOMENT_ORDER,
                         _sites_of(state), power=MOMENT_POWER, rho_fn=rho_fn)
    ratio = X / I if I > 0 else float("nan")
    return X, I, ratio


def _sites_of(state):
    A = state.basis.A
    uniq = []
    for row in A:
        if not any(np.allclose(row, u) for u in uniq):
            uniq.append(row)
    return np.array(uniq)


# ---------------------------------------------------------------------------
# F1 -- complex vortex orbitals
# ---------------------------------------------------------------------------
def _fail(log, fails, family, label, params, reason):
    """Record a construction failure/skip explicitly (never silent)."""
    fails.append(dict(family=family, label=label, params=params, reason=str(reason)))
    log(f"  [SKIP] {family} {label} {params}: {reason}")


def family1(log, rows, fails):
    log("F1 complex vortex orbitals")
    # single-centre pure vortices (x+iy)^m
    for m in (1, 2, 3):
        for alpha in (0.4, 0.7, 1.1, 1.8):
            s = make_vortex_state([((0.0, 0.0, 0.0), m, 1.0)], alpha,
                                  f"vortex_single_m{m}", f"m={m},a={alpha}", "single")
            _record(log, rows, "F1", s, extra=dict(m=m))
    # toroidal superpositions: ring of same-m vortices with azimuthal phase
    for m in (1, 2):
        for nring in (4, 6, 8):
            for radius in (1.0, 1.6):
                cc = []
                for i in range(nring):
                    ang = 2 * PI * i / nring
                    centre = (radius * math.cos(ang), radius * math.sin(ang), 0.0)
                    cc.append((centre, m, np.exp(1j * m * ang)))
                try:
                    s = make_vortex_state(cc, 1.0 / radius ** 2,
                                          f"vortex_toroid_m{m}_n{nring}",
                                          f"m={m},n={nring},R={radius}", "toroid")
                except Exception as exc:  # noqa: BLE001
                    _fail(log, fails, "F1", f"vortex_toroid_m{m}_n{nring}",
                          f"m={m},n={nring},R={radius}", exc)
                    continue
                _record(log, rows, "F1", s, extra=dict(m=m))
    # mixed s/p/d complex phases on two/three centres, broken T-reversal
    rng = np.random.default_rng(20)
    for trial in range(8):
        k = rng.integers(2, 4)
        sites = rng.normal(scale=1.0, size=(k, 3))
        cc = []
        for i in range(k):
            m = int(rng.integers(1, 4))
            cc.append((tuple(sites[i]), m, np.exp(1j * rng.uniform(0, 2 * PI))))
        try:
            s = make_vortex_state(cc, float(rng.uniform(0.6, 1.6)),
                                  f"vortex_mixed_{trial}", f"k={k}", "mixed")
        except Exception as exc:  # noqa: BLE001
            _fail(log, fails, "F1", f"vortex_mixed_{trial}", f"k={k}", exc)
            continue
        _record(log, rows, "F1", s, extra=dict(m=None))

    # RANK >= 2 genuinely complex states (broken time reversal): a single-orbital
    # projector has a real ring product, so a nonzero normalised ring invariant
    # requires at least two occupied orbitals with non-trivial relative phases.
    family1_rank2(log, rows, fails)


def family1_rank2(log, rows, fails):
    log("F1b rank>=2 complex (broken time-reversal) states")
    rng = np.random.default_rng(77)
    # (a) single-centre angular shell on ONE non-redundant Cartesian basis:
    # p_x, p_y, p_z, d_xy, d_xz, d_yz, and the two l=|m| vortex orbitals
    #   v_+ = (p_x + i p_y)/sqrt2,  v_- = (p_x - i p_y)/sqrt2
    # occupied with UNEQUAL weights so that the 1-RDM breaks time reversal.
    shell_pows = [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 0], [1, 0, 1], [0, 1, 1]]
    for alpha in (0.5, 0.9, 1.4):
        cen = [(0.0, 0.0, 0.0)] * len(shell_pows)
        exps = [alpha] * len(shell_pows)
        basis = core.CGBasis(cen, exps, shell_pows)
        S = basis.S
        idx = {tuple(p): i for i, p in enumerate(shell_pows)}
        vp = np.zeros(basis.n, dtype=complex)
        vp[idx[(1, 0, 0)]] = 1.0; vp[idx[(0, 1, 0)]] = 1.0j
        vm = np.zeros(basis.n, dtype=complex)
        vm[idx[(1, 0, 0)]] = 1.0; vm[idx[(0, 1, 0)]] = -1.0j
        pz = np.zeros(basis.n, dtype=complex); pz[idx[(0, 0, 1)]] = 1.0
        orbs = [vp, vm, pz]
        O = np.array(orbs).T
        G = O.conj().T @ S @ O
        evG, vecG = np.linalg.eigh(G)
        if evG.min() <= 1e-10:
            _fail(log, fails, "F1", "vortex_shell_rank3", f"a={alpha}",
                  f"near-singular orbital Gram (min eig {evG.min():.2e})")
            continue
        O = O @ ((vecG / np.sqrt(evG)) @ vecG.conj().T)      # S-orthonormalise
        occ = np.array([0.9, 0.3, 0.6])                       # unequal -> complex RDM
        s = st.State(cen, exps, shell_pows, orb_coeff=O, occ=occ,
                     label="vortex_shell_rank3", params=f"a={alpha}", geometry="single")
        _record(log, rows, "F1", s, extra=dict(m=None))

    # (b) random complex multi-orbital states on 2-4 centres with p/d functions
    for trial in range(10):
        k = int(rng.integers(2, 5))
        sites = rng.normal(scale=1.1, size=(k, 3))
        cen, exps, pows = [], [], []
        for i in range(k):
            for pw in ([0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1]):
                cen.append(tuple(sites[i])); exps.append(float(rng.uniform(0.6, 1.8))); pows.append(pw)
        basis = core.CGBasis(cen, exps, pows)
        try:
            Sinv, _ = st.lowdin(basis.S)
        except np.linalg.LinAlgError as exc:
            _fail(log, fails, "F1", f"complex_multi_{trial}", f"k={k}", exc)
            continue
        nocc = int(rng.integers(2, min(5, basis.n)))
        M = rng.normal(size=(basis.n, nocc)) + 1j * rng.normal(size=(basis.n, nocc))
        Q, _ = np.linalg.qr(M)
        orb = Sinv @ Q
        occ = np.sort(rng.uniform(0.2, 1.0, size=nocc))[::-1]
        s = st.State(cen, exps, pows, orb_coeff=orb, occ=occ,
                     label=f"complex_multi_{trial}", params=f"k={k},nocc={nocc}", geometry="multi")
        _record(log, rows, "F1", s, extra=dict(m=None))


# ---------------------------------------------------------------------------
# F2 -- multi-centre p, d Gaussians, larger N
# ---------------------------------------------------------------------------
def _geometry(kind, N, scale):
    if kind == "cube" and N == 8:
        return st.polyhedron("cube", scale)
    if kind == "tetra" and N == 4:
        return st.polyhedron("tetra", scale)
    if kind == "octa" and N == 6:
        return st.polyhedron("octa", scale)
    if kind == "icosa" and N == 12:
        return st.polyhedron("icosa", scale)
    if kind == "chain":
        return st.chain_sites(N, scale)
    if kind == "fib":
        return st.fibonacci_sphere(N, scale)
    if kind == "core_halo":
        pts = [(0.0, 0.0, 0.0)]
        pts += st.fibonacci_sphere(N - 1, scale)
        return pts
    if kind == "asym":
        a = st.fibonacci_sphere(max(1, N // 2), scale)
        b = st.fibonacci_sphere(N - len(a), scale * 1.8)
        return [tuple(np.asarray(p) + np.array([2.2, 0.0, 0.0])) for p in b] + a
    return None


_PD = [[1, 0, 0], [0, 1, 0], [0, 0, 1], [2, 0, 0], [0, 2, 0], [0, 0, 2],
       [1, 1, 0], [1, 0, 1], [0, 1, 1]]


def family2(log, rows, fails):
    log("F2 multi-centre p,d Gaussians, larger N")
    rng = np.random.default_rng(42)
    Ns = (4, 8, 12, 16, 20, 24, 32)
    for N in Ns:
        geos = [("chain", (0.9, 1.6)), ("fib", (1.1, 2.0)),
                ("core_halo", (1.3,)), ("asym", (1.2,))]
        for kind in ("cube", "tetra", "octa", "icosa"):
            geos.append((kind, (0.9, 1.5)))
        # one primitive per site (n = N) keeps the pair count at N(N+1)/2 and the
        # exchange cheap even at N=32; a 2-primitive contraction (n = 2N) is used
        # only up to N=16.
        modes = ["p_axial", "d_mixed", "p_complex"]
        if N <= 16:
            modes.append("sp_contract")
        for kind, scales in geos:
            for scale in scales:
                sites = _geometry(kind, N, scale)
                if sites is None or len(sites) != N:
                    # geometry not defined for this (kind, N): a deliberate
                    # geometry/N incompatibility, recorded as a skip not a crash.
                    _fail(log, fails, "F2", f"f2_{kind}", f"N={N},scale={scale}",
                          "geometry undefined for this N" if sites is None
                          else f"geometry gave {len(sites)} sites != N={N}")
                    continue
                for mode in modes:
                    try:
                        s = _build_f2(sites, N, mode, rng, kind, scale)
                    except Exception as exc:  # noqa: BLE001
                        _fail(log, fails, "F2", f"f2_{mode}", f"{kind},N={N},scale={scale}", exc)
                        continue
                    if s is None:
                        _fail(log, fails, "F2", f"f2_{mode}", f"{kind},N={N},scale={scale}",
                              "near-singular overlap (Loewdin failed)")
                        continue
                    _record(log, rows, "F2", s)


def _build_f2(sites, N, mode, rng, kind, scale):
    sites = np.asarray(sites, dtype=float)
    alpha = 1.0 / max(0.4, (scale * 0.9)) ** 2
    cen, exps, pows = [], [], []
    for i in range(N):
        d = sites[i]
        nrm = np.linalg.norm(d)
        axis = int(np.argmax(np.abs(d))) if nrm > 1e-9 else 0
        if mode in ("p_axial", "p_complex"):
            pw = [0, 0, 0]; pw[axis] = 1
            cen.append(sites[i]); exps.append(alpha); pows.append(pw)
        elif mode == "d_mixed":
            pw = [0, 0, 0]; pw[axis] = 2
            cen.append(sites[i]); exps.append(alpha); pows.append(pw)
        else:  # sp_contract: s and p on each site (2 prims per orbital)
            cen.append(sites[i]); exps.append(alpha); pows.append([0, 0, 0])
            pw = [0, 0, 0]; pw[axis] = 1
            cen.append(sites[i]); exps.append(alpha * 1.4); pows.append(pw)
    basis = core.CGBasis(cen, exps, pows)
    try:
        Sinv, _ = st.lowdin(basis.S)
    except np.linalg.LinAlgError:
        return None
    nprim = basis.n
    if mode in ("sp_contract", "p_complex"):
        # N genuinely complex occupied orbitals (broken time-reversal)
        M = rng.normal(size=(nprim, N)) + 1j * rng.normal(size=(nprim, N))
        Q, _ = np.linalg.qr(M)
        orb = Sinv @ Q
        occ = np.ones(N)
        label = "f2_sp" if mode == "sp_contract" else "f2_pcomplex"
        params = f"{kind},N={N},scale={scale}"
    else:
        orb = Sinv[:, :N] if nprim >= N else Sinv
        occ = np.ones(orb.shape[1])
        label, params = f"f2_{mode}", f"{kind},N={N},scale={scale}"
    s_proj = st.State(cen, exps, pows, orb_coeff=orb, occ=occ,
                      label=label + "_proj", params=params + ",proj", geometry=kind)
    occ_frac = occ.copy()
    if occ_frac.size >= 2:
        occ_frac[-1] = 0.5
        occ_frac[-2] = 0.75
    s_frac = st.State(cen, exps, pows, orb_coeff=orb, occ=occ_frac,
                      label=label + "_frac", params=params + ",frac", geometry=kind)
    s_proj._sibling = s_frac
    return s_proj


# ---------------------------------------------------------------------------
# F3 -- N=8 Lane--Emden post-contact overlap
# ---------------------------------------------------------------------------
def family3(log, rows, fails):
    log("F3 N=8 Lane--Emden post-contact overlap")
    drop = core.EmdenDroplet()
    alphas, coeffs = drop.gaussian_fit(n_g=8)
    # single-orbital calibration
    gb = core.CGBasis([[0.0, 0.0, 0.0]] * len(alphas), list(alphas), [[0, 0, 0]] * len(alphas))
    cc = coeffs / math.sqrt(float(coeffs @ gb.S @ coeffs))
    Pg = np.outer(cc, cc).astype(complex)
    cal_ratio = gb.exchange(Pg) / core.spherical_moment(gb, Pg, (80, 40, 80), r_max=14.0, power=1.6)
    log(f"  single-orbital fit calibration X/I={cal_ratio:.9f} "
        f"(C_1={core.C_1_REF:.9f}, rel {abs(cal_ratio/core.C_1_REF-1):.2e})")
    # N=8 cube of droplets; contact at L/R=2 with R=1 means half-edge = 1.
    for LR in (2.0, 1.8, 1.6, 1.5, 1.4, 1.3, 1.2, 1.1, 1.0, 0.85, 0.7):
        half = LR / 2.0 * 1.0          # R = 1, cube half-edge so centre-centre edge = L
        sites = st.polyhedron("cube", half)
        cen, exps, pows = [], [], []
        for s_ in sites:
            for a_ in alphas:
                cen.append(s_); exps.append(float(a_)); pows.append([0, 0, 0])
        basis = core.CGBasis(cen, exps, pows)
        # orbital i = droplet-fitted orbital centred on site i
        orb = np.zeros((basis.n, 8), dtype=complex)
        for i in range(8):
            orb[i * len(alphas):(i + 1) * len(alphas), i] = coeffs
        # Loewdin-orthonormalise the 8 (overlapping) droplet orbitals
        G = orb.conj().T @ basis.S @ orb
        evG, vecG = np.linalg.eigh(G)
        if evG.min() <= 1e-10:
            _fail(log, fails, "F3", "emden_N8", f"L/R={LR}",
                  f"near-singular droplet Gram ({evG.min():.2e})")
            continue
        Ginvh = (vecG / np.sqrt(evG)) @ vecG.conj().T
        orb_on = orb @ Ginvh
        s = st.State(cen, exps, pows, orb_coeff=orb_on, occ=np.ones(8),
                     label="emden_N8", params=f"L/R={LR}", geometry="cube_droplets")
        _record(log, rows, "F3", s, extra=dict(LR=LR, min_droplet_gram_eig=float(evG.min())))


# ---------------------------------------------------------------------------
def ring_fields(state):
    """Real-space ring invariant, witness points and class for a state.

    The authoritative ``ring_invariant`` is the gauge-invariant REAL-SPACE value
    from the reconstructed 1-RDM kernel; the basis-matrix product is kept only as
    a (non-gauge-invariant) diagnostic.
    """
    rsv, wit, prod = state.max_realspace_ring()
    bm, triple, _ = state.max_ring_invariant(max_triples=120)
    genuine = rsv > 1e-6
    witness = [[float(c) for c in p] for p in wit] if (genuine and wit is not None) else None
    return dict(
        ring_invariant=float(rsv),
        ring_class=("genuinely_complex" if genuine else "no_nonzero_ring_on_probe_grid"),
        ring_witness=witness,
        ring_prod_re=float(prod.real) if genuine else 0.0,
        ring_prod_im=float(prod.imag) if genuine else 0.0,
        ring_basis_matrix_invariant=float(bm),
        ring_basis_triple=list(triple) if triple else None,
    )


def _record(log, rows, family, state, extra=None):
    chk = state.checks()
    X, I, ratio = eval_state(state)
    rf = ring_fields(state)
    rec = dict(family=family, label=state.label, params=state.params,
               n_prim=int(state.n_prim), n_orb=int(state.orb_coeff.shape[1]),
               X=float(X), I=float(I), ratio=float(ratio),
               trace_PS=chk["trace_PS"], min_occ=chk["min_occ"], max_occ=chk["max_occ"],
               hermiticity=chk["hermiticity"], orthonormality=chk["orthonormality"],
               min_overlap_eig=chk["min_overlap_eig"],
               exceeds_C1=bool(ratio > core.C_1_REF),
               exceeds_CPS_raw=bool(core.exceeds_ps(ratio)) if np.isfinite(ratio) else False,
               cube_test=float(core.cube_test(ratio)) if np.isfinite(ratio) else float("nan"),
               record=state.record())
    rec.update(rf)
    if extra:
        rec.update(extra)
    rows.append(rec)
    tag = "***RAW-EXCEED***" if rec["exceeds_CPS_raw"] else ("  >C1" if rec["exceeds_C1"] else "")
    log(f"  {family} {state.label:22s} {state.params:26s} N={chk['trace_PS']:6.3f} "
        f"X/I={ratio:.9f} ring={rf['ring_invariant']:.2e} "
        f"occ[{chk['min_occ']:.3f},{chk['max_occ']:.3f}] {tag}")
    sib = getattr(state, "_sibling", None)
    if sib is not None:
        _record(log, rows, family, sib, extra=extra)


def distinct_counts(rows):
    """Count distinct physical states and the full-rank complex-p coincidences.

    Two records are the same physical state when they share the primitive layout
    and their reconstructed 1-RDMs agree to 1e-9.  A full-rank projection built
    from complex orbitals (``f2_pcomplex_proj`` with n_orb = n_prim, occ = 1)
    equals ``S^{-1}`` independently of the complex mixing, so it coincides with
    the corresponding real ``f2_p_axial_proj``; these are counted separately so
    the headline record count is never overclaimed as distinct states.
    """
    from collections import defaultdict
    groups = defaultdict(list)
    for r in rows:
        rec = r["record"]
        sig = (tuple(np.round(np.ravel(rec["centres"]), 6)),
               tuple(np.round(rec["exponents"], 6)),
               tuple(map(tuple, rec["powers"])))
        groups[sig].append(r)
    n_distinct = 0
    n_dup = 0
    for _, grp in groups.items():
        Ps = [st.State.from_record(r["record"]).P() for r in grp]
        used = [False] * len(Ps)
        for a in range(len(Ps)):
            if used[a]:
                continue
            used[a] = True
            n_distinct += 1
            for b in range(a + 1, len(Ps)):
                if (not used[b] and Ps[a].shape == Ps[b].shape
                        and np.max(np.abs(Ps[a] - Ps[b])) < 1e-9):
                    used[b] = True
                    n_dup += 1
    coincide = 0
    for r in rows:
        if r["label"] == "f2_pcomplex_proj":
            s = st.State.from_record(r["record"])
            if np.max(np.abs(s.P() - np.linalg.inv(s.basis.S))) < 1e-8:
                coincide += 1
    return dict(n_distinct=n_distinct, n_duplicate=n_dup,
                n_pcomplex_proj_coincide_Sinv=coincide)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--families", default="1,2,3")
    ap.add_argument("--out", default=str(OUT / "scan_results.json"))
    args = ap.parse_args()
    fams = set(args.families.split(","))
    rows = []
    logs = []

    def log(msg):
        print(msg, flush=True)
        logs.append(msg)

    fails = []
    t0 = time.time()
    if "1" in fams:
        family1(log, rows, fails)
    if "2" in fams:
        family2(log, rows, fails)
    if "3" in fams:
        family3(log, rows, fails)
    dt = time.time() - t0
    rows_sorted = sorted(rows, key=lambda r: -(r["ratio"] if np.isfinite(r["ratio"]) else -1))
    raw_exc = [r for r in rows if r.get("exceeds_CPS_raw")]
    counts = distinct_counts(rows)
    out = dict(
        work_package="WP-4B-3",
        object="3D single-spin Perdew--Sun exchange bound X/I <= C_PS",
        C_PS=core.C_PS, C_1=core.C_1_REF,
        n_states=len(rows),
        n_distinct_states=counts["n_distinct"],
        n_duplicate_records=counts["n_duplicate"],
        n_pcomplex_proj_coincide_Sinv=counts["n_pcomplex_proj_coincide_Sinv"],
        n_genuinely_complex=sum(1 for r in rows if r.get("ring_invariant", 0.0) > 1e-6),
        n_construction_failures=len(fails),
        construction_failures=fails,
        elapsed_s=dt,
        moment_scheme=dict(partition="becke_fuzzy_voronoi", order=list(MOMENT_ORDER), power=MOMENT_POWER),
        top_by_ratio=rows_sorted[:25],
        raw_exceedances=raw_exc,
        rows=rows,
    )
    core.dump_json_strict(out, args.out)
    log(f"\n{len(rows)} states ({counts['n_distinct']} distinct, "
        f"{counts['n_duplicate']} duplicates, {counts['n_pcomplex_proj_coincide_Sinv']} "
        f"full-rank complex-p proj == S^-1) in {dt:.1f}s; max ratio="
        f"{rows_sorted[0]['ratio']:.9f} ({rows_sorted[0]['family']} {rows_sorted[0]['label']}); "
        f"{len(raw_exc)} raw C_PS exceedances; {len(fails)} construction failures")


if __name__ == "__main__":
    main()
