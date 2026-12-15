"""Probe 5D-0 core numerics: single-spin 3D Perdew--Sun exchange ratio on
real quantum-chemistry 1-RDMs (PySCF 2.15.1).

Quantities (single spin channel sigma, AO 1-RDM P = P_R + i P_I, Hermitian):

    X[gamma_sigma] = 1/2 sum_{m n l k} P_{m n} conj(P)_{l k} (m l | n k)
                   = 1/2 Tr(P_R K[P_R]) + 1/2 sum (m l|n k) P_{I,m n} P_{I,l k}
    I[rho_sigma]   = int rho_sigma(x)^{4/3} dx,  rho = sum P_{m n} phi_m phi_n
    ratio          = X / I  <=  C_PS = (1174/1000) * (3/4) (6/pi)^{1/3}

All routines are READ-ONLY w.r.t. the rest of the repository and emit no
personal filesystem paths.
"""
from __future__ import annotations

import math
from decimal import Decimal, getcontext

import numpy as np
from pyscf import gto, scf
from pyscf.dft import gen_grid, numint, radi

# --------------------------------------------------------------------------
# exact constants and the 60-digit Decimal cube test (shared with WP-4B-3)
# --------------------------------------------------------------------------
PS_NUM, PS_DEN = 1174, 1000
PI_REF = (
    "3.14159265358979323846264338327950288419716939937510582097494459230781640628620899"
)
C_DIRAC = 0.75 * (6.0 / math.pi) ** (1.0 / 3.0)        # 0.9305257363491001
C_PS = PS_NUM / PS_DEN * C_DIRAC                        # 1.0924372144738434
C_1_REF = 1.0918171857861902                           # Stage-3 Lane--Emden N=1 constant

# exact analytical single-spin calibration targets
CAL_GAUSSIAN = 2.0 ** -0.5 * (4.0 / 3.0) ** 1.5        # 1.0886621079036347
CAL_H_SLATER = 20.0 / 27.0 * math.pi ** (1.0 / 3.0)    # 1.0848828796752024


def cube_test(ratio: float, margin: float = 0.0) -> float:
    """Sign of ``32*pi*1000^3*(ratio+margin)^3 - 81*1174^3`` in 60-digit Decimal.

    Positive  <=>  ratio + margin > C_PS.
    """
    getcontext().prec = 60
    r = Decimal(repr(float(ratio) + float(margin)))
    lhs = r ** 3 * 32 * Decimal(PI_REF) * Decimal(PS_DEN) ** 3
    rhs = 81 * Decimal(PS_NUM) ** 3
    return float(lhs - rhs)


def verdict_for_ratio(ratio: float) -> str:
    """Per-probe verdict discipline: never assert COUNTEREXAMPLE here."""
    return "CANDIDATE_REQUIRES_VERIFICATION" if cube_test(ratio) > 0.0 else "BELOW_C_PS"


# --------------------------------------------------------------------------
# exchange functional X[gamma_sigma]
# --------------------------------------------------------------------------
def X_direct(mol: gto.Mole, P: np.ndarray) -> float:
    """Exact 4-index contraction X = 1/2 sum (m l|n k) P_{m n} conj(P)_{l k}.

    Authoritative route; used as ground truth for the get_k cross-check.
    ``mol.intor('int2e')`` returns eri[i,j,k,l] = (i j | k l) (chemist).
    """
    P = np.asarray(P)
    eri = mol.intor("int2e")
    X = 0.5 * np.einsum("mlnk,mn,lk->", eri, P, P.conj())
    return float(X.real)


def X_getk(mol: gto.Mole, P: np.ndarray) -> float:
    """X via the HF exchange matrix K[P] (fast, no full ERI tensor).

    Handles complex Hermitian P by splitting into the symmetric real part
    P_R and the antisymmetric imaginary part P_I:
        X = 1/2 Tr(P_R K[P_R]) + 1/2 sum (m l|n k) P_{I,m n} P_{I,l k}
    The second term equals -1/2 Tr(P_I K[P_I]) because P_I^T = -P_I.
    """
    P = np.asarray(P)
    PR = P.real.copy()
    KR = scf.hf.get_jk(mol, PR, hermi=1)[1]
    X = 0.5 * float(np.einsum("ij,ji->", PR, KR))
    if np.iscomplexobj(P) and np.any(P.imag):
        PI = P.imag.copy()                       # antisymmetric: PI^T = -PI
        eri = mol.intor("int2e")
        # 1/2 sum (m l|n k) P_{I,m n} P_{I,l k}  (positive sign, per the task)
        X += 0.5 * float(np.einsum("mlnk,mn,lk->", eri, PI, PI))
    return float(X)


def X_both(mol: gto.Mole, P: np.ndarray, want_direct: bool) -> dict:
    """Return X from get_k and (optionally) from the direct ERI contraction
    plus their relative difference."""
    xk = X_getk(mol, P)
    out = {"X": xk, "X_getk": xk}
    if want_direct:
        xd = X_direct(mol, P)
        out["X_direct"] = xd
        out["X_route_rel_diff"] = abs(xk - xd) / max(abs(xd), 1e-30)
    return out


# --------------------------------------------------------------------------
# density integral I[rho_sigma] = int rho^{4/3}  via two independent grids
# --------------------------------------------------------------------------
_GRID_ROUTES = {
    "treutler_L5": (5, radi.treutler),
    "mura_knowles_L7": (7, radi.mura_knowles),
}


def _rho_on_grid(mol: gto.Mole, P: np.ndarray, coords: np.ndarray) -> np.ndarray:
    """rho(r) = sum_{m n} P_{m n} phi_m(r) phi_n(r).  Real AO basis + Hermitian
    P => only Re(P) contributes (P_I antisym against symmetric phi_m phi_n)."""
    ao = numint.eval_ao(mol, coords, deriv=0)          # (ngrid, nao), real
    PR = np.asarray(P).real
    tmp = ao @ PR
    rho = np.einsum("gm,gm->g", tmp, ao)
    return rho


def I_one_grid(mol: gto.Mole, P: np.ndarray, level: int, radi_method) -> tuple:
    grids = gen_grid.Grids(mol)
    grids.level = level
    grids.radi_method = radi_method
    grids.build(with_non0tab=False)
    rho = _rho_on_grid(mol, P, grids.coords)
    neg = float(-rho[rho < 0].sum()) if np.any(rho < 0) else 0.0
    rho = np.clip(rho, 0.0, None)
    I = float(np.einsum("g,g->", grids.weights, rho ** (4.0 / 3.0)))
    return I, grids.weights.size, neg


def I_both(mol: gto.Mole, P: np.ndarray) -> dict:
    out = {}
    vals = {}
    for name, (lvl, rm) in _GRID_ROUTES.items():
        I, npts, neg = I_one_grid(mol, P, lvl, rm)
        vals[name] = I
        out[f"I_{name}"] = I
        out[f"npts_{name}"] = npts
        out[f"neg_rho_mass_{name}"] = neg
    a, b = vals["treutler_L5"], vals["mura_knowles_L7"]
    out["I"] = b                                   # finer grid is the reported value
    out["I_rel_spread"] = abs(a - b) / max(abs(b), 1e-30)
    return out


# --------------------------------------------------------------------------
# gauge-invariant 3-point ring invariant (broken time-reversal witness)
# --------------------------------------------------------------------------
def ring_invariant(mol: gto.Mole, P: np.ndarray, seed: int = 20261213,
                   n_triples: int = 48) -> dict:
    """max_{x,y,z} |Im[ gamma(x,y) gamma(y,z) gamma(z,x) ]| over random triples.

    Real gamma => identically 0; a nonzero value certifies a genuinely complex
    (broken-TRS) 1-RDM in a gauge-invariant way."""
    rng = np.random.default_rng(seed)
    P = np.asarray(P)
    best = 0.0
    best_wit = None
    scale = 1.5
    for _ in range(n_triples):
        pts = rng.normal(scale=scale, size=(3, 3))
        ao = numint.eval_ao(mol, pts, deriv=0)             # (3, nao)
        g = np.einsum("am,mn,bn->ab", ao, P, ao)           # gamma(a,b)
        R = float(np.imag(g[0, 1] * g[1, 2] * g[2, 0]))
        if abs(R) > abs(best):
            best = R
            best_wit = pts.tolist()
    return {"ring_invariant": best, "ring_witness": best_wit,
            "genuinely_complex": abs(best) > 1e-6}


# --------------------------------------------------------------------------
# full ratio evaluation for one (mol, P_sigma) single-spin state
# --------------------------------------------------------------------------
def eval_state(mol: gto.Mole, P: np.ndarray, want_direct: bool = False,
               want_ring: bool = False) -> dict:
    P = np.asarray(P)
    S = mol.intor("int1e_ovlp")
    N_sigma = float(np.real(np.einsum("ij,ji->", P, S)))
    # occupation spectrum of S^{1/2} P S^{1/2} must lie in [0, 1]
    w = np.linalg.eigvalsh(S)
    Sh = _mat_pow(S, 0.5)
    occ = np.linalg.eigvalsh(Sh @ P @ Sh).real
    rec = {"N_sigma": N_sigma, "occ_min": float(occ.min()),
           "occ_max": float(occ.max())}
    rec.update(X_both(mol, P, want_direct))
    rec.update(I_both(mol, P))
    rec["ratio"] = rec["X"] / rec["I"] if rec["I"] > 0 else float("nan")
    rec["cube_test"] = cube_test(rec["ratio"])
    rec["ratio_margin_C_PS"] = C_PS - rec["ratio"]
    rec["ratio_margin_C_1"] = C_1_REF - rec["ratio"]
    rec["verdict"] = verdict_for_ratio(rec["ratio"])
    if want_ring:
        rec.update(ring_invariant(mol, P))
    return rec


def _mat_pow(M: np.ndarray, p: float) -> np.ndarray:
    w, v = np.linalg.eigh(M)
    w = np.clip(w, 1e-14, None)
    return (v * (w ** p)) @ v.conj().T
