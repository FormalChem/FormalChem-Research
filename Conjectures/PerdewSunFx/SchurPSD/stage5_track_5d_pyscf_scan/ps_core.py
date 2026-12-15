"""WP-5D-1 core numerics: calibrated single-spin 3D Perdew--Sun exchange ratio
on real quantum-chemistry 1-RDMs (PySCF 2.15.1).

Single spin channel sigma, AO 1-RDM P = P_R + i P_I (Hermitian):

    X[gamma_sigma] = 1/2 sum_{m n l k} P_{m n} conj(P)_{l k} (m l | n k)
    I[rho_sigma]   = int rho_sigma(x)^{4/3} dx,   rho = sum P_{m n} phi_m phi_n
    ratio          = X / I  <=  C_PS = (1174/1000) * (3/4) (6/pi)^{1/3}

Two genuinely independent algorithms compute X on 100% of states:
  Route 1  AO exchange matrix via pyscf.scf.hf.get_jk: real part from
           get_jk(P_R, hermi=1), the antisymmetric imaginary part from the
           independent get_jk(P_I, hermi=0) with the exact sign convention
           -1/2 Tr(P_I K[P_I]) = +1/2 sum (ml|nk) P_{I,mn} P_{I,lk}.
  Route 2  memory-safe chunked MO-basis contraction 1/2 sum_ij n_i n_j G[i,j]
           over the occupied complex natural orbitals C_sigma (never forms the
           dense nao^4 ERI tensor; < 2 GiB RSS even for 160-AO H2/aug-cc-pV5Z).

I uses two independent DFT grids (treutler-L5 vs mura_knowles-L7).  The
gauge-invariant real-space ring invariant is the Stage-4 non-negative
normalized form R = |Im(g_xy g_yz g_zx)| / |g_xy g_yz g_zx| >= 0, re-verified
at the saved spatial witness in 60-digit Decimal.

All routines are READ-ONLY w.r.t. the rest of the repository and emit no
personal filesystem paths.
"""
from __future__ import annotations

import json
import math
import re
from decimal import Decimal, InvalidOperation, getcontext, localcontext
from pathlib import Path

import numpy as np
from pyscf import gto, scf
from pyscf.scf import hf
from pyscf.dft import gen_grid, numint, radi

# --------------------------------------------------------------------------
# exact constants and the 60-digit Decimal cube test (shared with WP-4B-3)
# --------------------------------------------------------------------------
PS_NUM, PS_DEN = 1174, 1000
# pi to 80 digits, used only inside the exact cube test.
PI_REF = (
    "3.14159265358979323846264338327950288419716939937510582097494459230781640628620899"
)
C_DIRAC = 0.75 * (6.0 / math.pi) ** (1.0 / 3.0)        # 0.9305257363491
C_PS = PS_NUM / PS_DEN * C_DIRAC                        # 1.0924372144738432
C_1_REF = 1.0918171857861902                           # Stage-3 Lane--Emden N=1 constant

# exact analytical single-spin calibration targets
CAL_GAUSSIAN = 2.0 ** -0.5 * (4.0 / 3.0) ** 1.5        # 1.0886621079036347
CAL_H_SLATER = 20.0 / 27.0 * math.pi ** (1.0 / 3.0)    # 1.0848828796752024


def cube_test(ratio: float, margin: float = 0.0) -> float:
    """Sign of ``32*pi*1000^3*(ratio+margin)^3 - 81*1174^3`` in 60-digit Decimal.

    Positive  <=>  ratio + margin > C_PS.  The binary64 ``ratio`` (coming from
    binary64 quadrature / exchange numerics) is the sole source of float input;
    the comparison against the exact rational threshold is carried in 60 digits.
    """
    getcontext().prec = 60
    r = Decimal(repr(float(ratio) + float(margin)))
    lhs = r ** 3 * 32 * Decimal(PI_REF) * Decimal(PS_DEN) ** 3
    rhs = 81 * Decimal(PS_NUM) ** 3
    return float(lhs - rhs)


def exceeds_ps(ratio: float, margin: float = 0.0) -> bool:
    return cube_test(ratio, margin) > 0.0


def ratio_margin(ratio: float) -> float:
    return C_PS - ratio


def verdict_for_ratio(ratio: float) -> str:
    """Per-state verdict discipline: never assert COUNTEREXAMPLE here."""
    return "CANDIDATE_REQUIRES_VERIFICATION" if cube_test(ratio) > 0.0 else "BELOW_C_PS"


# --------------------------------------------------------------------------
# strict RFC 8259 JSON helpers (no NaN/Infinity, no duplicate keys)
# --------------------------------------------------------------------------
def _is_finite_num(v) -> bool:
    if not isinstance(v, (int, float)) or isinstance(v, bool):
        return False
    try:
        return math.isfinite(float(v))
    except OverflowError:
        return False


def _pos_overflow_int(v) -> bool:
    return isinstance(v, int) and not isinstance(v, bool) and v > 0 and not _is_finite_num(v)


def _pos_overflow_int_str(v) -> bool:
    if not isinstance(v, str):
        return False
    s = v.strip()
    if not s or not s.isascii() or not s.isdigit() or s.startswith("0"):
        return False
    if len(s) > 309:
        return True
    try:
        return not math.isfinite(float(s))
    except OverflowError:
        return True


def _pos_nonfinite_float_sentinel(v) -> bool:
    """True iff ``v`` is a positive non-finite JSON float sentinel such as
    ``'<nonfinite_float:1e320>'`` or ``'<nonfinite_float:inf>'`` (excludes
    negative sentinels like ``'<nonfinite_float:-1e320>'`` and NaN)."""
    if not isinstance(v, str):
        return False
    if not (v.startswith("<nonfinite_float:") and v.endswith(">")):
        return False
    inner = v[len("<nonfinite_float:"):-1].strip()
    if not inner or inner.startswith("-"):
        return False
    if inner.lower() in ("nan", "+nan"):
        return False
    return True


def _overflow_int_str(v) -> bool:
    if not isinstance(v, str):
        return False
    s = v.strip()
    if s.startswith("-"):
        return _pos_overflow_int_str(s[1:])
    return _pos_overflow_int_str(s)


def _normalize_raw_scalar(v):
    """Canonicalise a raw scalar for verbatim exceedance preservation:
    exact Python ints with ``|v| > 2**53`` retain exact integer precision
    (or stringify verbatim if overflowing binary64 float, whether positive or
    negative); smaller finite numbers become float; overflowing digit strings
    and non-finite float sentinels pass through verbatim; everything else
    becomes None."""
    if isinstance(v, int) and not isinstance(v, bool):
        if not _is_finite_num(v):
            try:
                return str(v)
            except ValueError:
                return "<overflow_int>"
        if abs(v) > (1 << 53):
            return int(v)
        return float(v)
    if _is_finite_num(v):
        return float(v)
    if _overflow_int_str(v):
        return v.strip()
    if isinstance(v, str) and v.startswith("<nonfinite_float:") and v.endswith(">"):
        return v
    return None


_PATH_RE = re.compile(r"/(?:home|mnt|Users)/[^\s\"',;)\]]+")


def scrub_path(s):
    """Replace any personal filesystem path with ``<path>`` (output boundary)."""
    return _PATH_RE.sub("<path>", s) if isinstance(s, str) else s


def _json_safe(obj):
    if isinstance(obj, float):
        return obj if math.isfinite(obj) else f"<nonfinite_float:{obj}>"
    if isinstance(obj, str):
        return scrub_path(obj)
    if isinstance(obj, (list, tuple)):
        return [_json_safe(x) for x in obj]
    if isinstance(obj, dict):
        return {(scrub_path(k) if isinstance(k, str) else k): _json_safe(v)
                for k, v in obj.items()}
    return obj


def _reject_dup_keys(pairs):
    obj = {}
    for k, v in pairs:
        if k in obj:
            raise ValueError(f"duplicate JSON key {k!r}")
        obj[k] = v
    return obj


def _reject_constant(name):
    raise ValueError(f"forbidden JSON constant {name!r}")


def _parse_finite_float(token: str):
    v = float(token)
    if math.isfinite(v):
        return v
    return f"<nonfinite_float:{token}>"


def dump_json_strict(obj, path) -> None:
    text = json.dumps(_json_safe(obj), indent=1, sort_keys=False, allow_nan=False)
    Path(path).write_text(text + "\n")


def load_json_strict(path):
    return json.loads(
        Path(path).read_text(),
        object_pairs_hook=_reject_dup_keys,
        parse_constant=_reject_constant,
        parse_float=_parse_finite_float,
    )


def clean_for_json(obj):
    """Recursively convert numpy scalars/arrays to plain JSON, mapping
    non-finite floats to None (callers that must preserve overflow verbatim use
    ``_normalize_raw_scalar`` instead)."""
    if isinstance(obj, dict):
        return {(scrub_path(k) if isinstance(k, str) else k): clean_for_json(v)
                for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [clean_for_json(v) for v in obj]
    if isinstance(obj, np.ndarray):
        return clean_for_json(obj.tolist())
    if isinstance(obj, (np.floating,)):
        f = float(obj)
        return f if math.isfinite(f) else None
    if isinstance(obj, (np.integer,)):
        return int(obj)
    if isinstance(obj, (np.bool_,)):
        return bool(obj)
    if isinstance(obj, float):
        return obj if math.isfinite(obj) else None
    if isinstance(obj, str):
        return scrub_path(obj)
    return obj


# --------------------------------------------------------------------------
# canonical physical-state fingerprint for duplicate detection (P1-1)
# --------------------------------------------------------------------------
import hashlib  # noqa: E402


def _canon_P_bytes(C, occ) -> bytes:
    """Reconstruct P = C diag(occ) C^H and canonicalise it: round real/imag to
    8 digits (robust to threaded-BLAS jitter) and normalise -0.0 to +0.0 so two
    numerically identical 1-RDMs hash identically."""
    C = np.asarray(C, dtype=complex)
    occ = np.asarray(occ, dtype=float)
    P = (C * occ) @ C.conj().T
    R = np.round(P.real, 8)
    I = np.round(P.imag, 8)
    R[R == 0.0] = 0.0
    I[I == 0.0] = 0.0
    return R.tobytes() + I.tobytes()


def _canon_atom_key(atom) -> str:
    """Canonical numeric molecular geometry key via PySCF's geometry parser:
    ``(symbol, round(x, 8), round(y, 8), round(z, 8))`` in Bohr with
    ``-0.0 -> 0.0`` so string formatting variants (``'0.0'`` vs ``'0.00'`` vs
    ``'0.000'``) produce the exact same fingerprint."""
    parsed = gto.mole.format_atom(atom)
    if not parsed:
        raise ValueError("empty atom specification")
    parts = []
    for sym, xyz in parsed:
        coords = []
        for c in xyz:
            fc = float(c)
            if not math.isfinite(fc):
                raise ValueError("non-finite atom coordinate")
            v = round(fc, 8)
            if v == 0.0:
                v = 0.0
            coords.append(f"{v:.8f}")
        parts.append(f"{str(sym).strip()}:{','.join(coords)}")
    return ";".join(parts)


def _to_finite_decimal(v):
    """Convert an int, finite float, or positive-overflow-int string to Decimal
    without binary64 overflow; returns None for booleans/non-numeric/non-finite."""
    if isinstance(v, bool):
        return None
    if isinstance(v, int):
        try:
            return Decimal(v)
        except Exception:   # noqa: BLE001
            return None
    if isinstance(v, float):
        if not math.isfinite(v):
            return None
        return Decimal(repr(v))
    if _pos_overflow_int_str(v):
        try:
            return Decimal(v.strip())
        except InvalidOperation:
            return None
    return None


def _ratio_pair_exceeds_ps(x_val, i_val) -> bool:
    """Exact/overflow-safe check of ``X / I >= C_PS`` using high-precision
    Decimal arithmetic so binary64 overflow (e.g. ``X=1e308, I=1e-10``) and
    overflowing integers (e.g. ``X=10**320, I=1``) are never dropped."""
    if isinstance(x_val, bool) or isinstance(i_val, bool):
        return False
    # positive non-finite sentinel X over positive finite I => +inf >= C_PS
    if _pos_nonfinite_float_sentinel(x_val):
        di = _to_finite_decimal(i_val)
        return bool(di is not None and di > 0)
    dx = _to_finite_decimal(x_val)
    di = _to_finite_decimal(i_val)
    if dx is None or di is None or di <= 0 or dx <= 0:
        # huge int X that exceeded Decimal bounds over positive finite I
        if (_pos_overflow_int(x_val) or _pos_overflow_int_str(x_val)) and di is not None and di > 0:
            return True
        return False
    with localcontext() as ctx:
        ctx.prec = 80
        ctx.Emax = 10 ** 9
        ctx.Emin = -(10 ** 9)
        try:
            r = dx / di
            if r >= Decimal(repr(C_PS)):
                return True
            lhs = (r ** 3) * 32 * Decimal(PI_REF) * (Decimal(PS_DEN) ** 3)
            rhs = 81 * (Decimal(PS_NUM) ** 3)
            return bool(lhs > rhs)
        except Exception:   # noqa: BLE001
            # e.g. Overflow inside r**3 for gigantic positive ratio
            return bool(dx > di * Decimal(2))


def _canon_basis_key(basis) -> str:
    """Canonical basis-set key matching PySCF's internal basis-name resolver
    (strips all whitespace, hyphens, underscores and lowercases), so variants
    such as ``'cc-p vdz'``, ``'cc-pVDZ'``, and ``'cc-pvdz'`` produce the exact
    same fingerprint."""
    if not isinstance(basis, str) or not basis.strip():
        raise ValueError("basis must be a non-empty string")
    try:
        norm = gto.basis._format_basis_name(basis)
        if isinstance(norm, str) and norm:
            return norm
    except Exception:   # noqa: BLE001
        pass
    return "".join(basis.split()).lower()


def _canon_mol_key(atom, basis, charge, spin, cart: bool) -> bytes:
    """Canonical physical identity of the PySCF Mole object: nuclear charges
    and Bohr coordinates (ignoring arbitrary atom-label suffixes like H0/H194)
    plus the actual resolved GTO basis shells (atom index, angular momentum,
    exponents, contraction coefficients), charge, spin, and cart flag.  Any
    string-level alias (``H0`` vs ``H194``, ``cc-pvdz@2s1p`` vs
    ``cc-pvdz@02s01p``, whitespace/case variants) that builds the exact same
    physical GTO basis collapses to one key."""
    mol = gto.M(atom=atom, basis=basis, charge=int(charge), spin=int(spin),
                cart=cart, verbose=0)
    h = hashlib.sha1()
    h.update(f"mol|{int(mol.charge)}|{int(mol.spin)}|{int(bool(mol.cart))}|{int(mol.natm)}|{int(mol.nbas)}|".encode())
    for ia in range(mol.natm):
        z = int(mol.atom_charge(ia))
        xyz = mol.atom_coord(ia)
        coords = []
        for c in xyz:
            fc = float(c)
            if not math.isfinite(fc):
                raise ValueError("non-finite atom coordinate")
            v = round(fc, 8)
            if v == 0.0:
                v = 0.0
            coords.append(f"{v:.8f}")
        h.update(f"A{z}:{','.join(coords)};".encode())
    for sh in range(mol.nbas):
        ia = int(mol.bas_atom(sh))
        ang = int(mol.bas_angular(sh))
        exps = np.round(np.asarray(mol.bas_exp(sh), dtype=float), 10)
        exps[exps == 0.0] = 0.0
        ctrs = np.round(np.asarray(mol.bas_ctr_coeff(sh), dtype=float), 10)
        ctrs[ctrs == 0.0] = 0.0
        h.update(f"S{ia},{ang},{exps.shape},{ctrs.shape}|".encode())
        h.update(exps.tobytes())
        h.update(ctrs.tobytes())
    return h.digest()


def state_fingerprint(atom, basis, charge, spin, C, occ, cart: bool = False) -> str:
    """Physical state identity from the resolved PySCF Mole (nuclear charges,
    Bohr geometry, resolved GTO shells, charge, spin, cart) + canonicalised P.
    Atom-label aliases ('H0' vs 'H194'), basis-string aliases ('cc-pvdz@2s1p'
    vs 'cc-pvdz@02s01p', whitespace/case), geometry formatting variants, and
    renamed copies all collapse to one fingerprint."""
    if type(cart) is not bool:
        raise TypeError(f"cart must be a bool, got {type(cart).__name__}")
    h = hashlib.sha1(_canon_mol_key(atom, basis, charge, spin, cart))
    h.update(_canon_P_bytes(C, occ))
    return h.hexdigest()


# --------------------------------------------------------------------------
# linear algebra: natural-orbital decomposition of a (complex) single-spin 1-RDM
# --------------------------------------------------------------------------
def mat_pow(M: np.ndarray, p: float) -> np.ndarray:
    w, v = np.linalg.eigh(M)
    w = np.clip(w, 1e-14, None)
    return (v * (w ** p)) @ v.conj().T


def natorb(S: np.ndarray, P: np.ndarray, tol: float = 1e-9):
    """Natural-orbital decomposition  P = sum_i n_i c_i c_i^H.

    Occupations n_i are the eigenvalues of S^{1/2} P S^{1/2}; the natural
    orbitals c_i (columns, AO basis) are S^{-1/2} times its eigenvectors, so
    c_i are S-orthonormal.  Returns (C [nao x nocc], occ [nocc]) keeping every
    natural orbital with |n_i| > tol (MP2 densities may carry slightly negative
    or >1 occupations; these are retained and reported downstream)."""
    Sh = mat_pow(S, 0.5)
    Sih = mat_pow(S, -0.5)
    M = Sh @ np.asarray(P) @ Sh
    M = 0.5 * (M + M.conj().T)
    w, U = np.linalg.eigh(M)
    keep = np.where(np.abs(w) > tol)[0]
    occ = w[keep].real
    C = Sih @ U[:, keep]
    return C, occ


# --------------------------------------------------------------------------
# exchange functional X[gamma_sigma]  --  two genuinely independent routes
# --------------------------------------------------------------------------
def X_direct(mol: gto.Mole, P: np.ndarray) -> float:
    """Reference 4-index contraction X = 1/2 sum (ml|nk) P_{mn} conj(P)_{lk}.

    Forms the dense nao^4 ERI tensor; used only for small-nao self-tests."""
    P = np.asarray(P)
    eri = mol.intor("int2e")                 # eri[m,l,n,k] = (ml|nk), chemist
    return float(np.einsum("mlnk,mn,lk->", eri, P, P.conj()).real) * 0.5


def X_route1_getjk(mol: gto.Mole, P: np.ndarray) -> float:
    """Route 1: AO exchange matrix K[P] via pyscf.scf.hf.get_jk.

    get_jk returns K[D]_{mn} = sum_{lk} (ml|nk) D_{lk}.  For Hermitian
    P = P_R + i P_I (P_R symmetric, P_I antisymmetric):
        X = 1/2 Tr(P_R K[P_R]) - 1/2 Tr(P_I K[P_I]),
    the second term computed from the INDEPENDENT antisymmetric build
    get_jk(P_I, hermi=0); -1/2 Tr(P_I K[P_I]) = +1/2 sum (ml|nk) P_{I,mn} P_{I,lk}."""
    P = np.asarray(P)
    PR = np.ascontiguousarray(P.real)
    KR = hf.get_jk(mol, PR, hermi=1, with_j=False)[1]
    X = 0.5 * float(np.einsum("ij,ji->", PR, KR))
    if np.iscomplexobj(P) and np.any(P.imag):
        PI = np.ascontiguousarray(P.imag)    # antisymmetric: PI^T = -PI
        KI = hf.get_jk(mol, PI, hermi=0, with_j=False)[1]
        X += -0.5 * float(np.einsum("ij,ji->", PI, KI))
    return float(X)


def _ao_chunks(mol: gto.Mole, ao_budget: int):
    """Yield (sh0, sh1, m0, m1) shell ranges whose AO span is <= ao_budget
    (always at least one shell), covering all nbas shells."""
    ao_loc = mol.ao_loc
    nbas = mol.nbas
    sh = 0
    while sh < nbas:
        sh1 = sh + 1
        while sh1 < nbas and (ao_loc[sh1 + 1] - ao_loc[sh]) <= ao_budget:
            sh1 += 1
        yield sh, sh1, int(ao_loc[sh]), int(ao_loc[sh1])
        sh = sh1


def X_route2_mo(mol: gto.Mole, C: np.ndarray, occ: np.ndarray,
                ao_budget: int = 8) -> float:
    """Route 2: memory-safe MO-basis contraction, genuinely independent of
    get_jk and seamless for complex orbitals.

        X = 1/2 sum_ij n_i n_j G[i,j],
        G[i,j] = sum_{mlnk} (ml|nk) C[m,i] conj(C[l,j]) conj(C[n,i]) C[k,j].

    The bra electron-1 AO pair (m,l) is half-transformed chunk-by-chunk over
    shell blocks fetched with mol.intor('int2e', shls_slice=...), so the dense
    nao^4 tensor is never allocated (peak RSS < 2 GiB for 160-AO states, where
    nocc is small)."""
    C = np.asarray(C, dtype=complex)
    occ = np.asarray(occ, dtype=float)
    nao, no = C.shape
    nbas = mol.nbas
    Cc = C.conj()
    W = np.zeros((no, no, nao, nao), dtype=complex)          # W[i,j,n,k]
    for sh0, sh1, m0, m1 in _ao_chunks(mol, ao_budget):
        blk = mol.intor("int2e", shls_slice=(sh0, sh1, 0, nbas, 0, nbas, 0, nbas),
                        aosym="s1")                           # blk[m,l,n,k]
        tmp = np.einsum("mlnk,mi->ilnk", blk, C[m0:m1], optimize=True)
        W += np.einsum("ilnk,lj->ijnk", tmp, Cc, optimize=True)
        del blk, tmp
    G = np.einsum("ijnk,ni,kj->ij", W, Cc, C, optimize=True)  # G[i,j]
    return 0.5 * float(np.einsum("i,j,ij->", occ, occ, G).real)


def X_dual(mol: gto.Mole, P: np.ndarray, C: np.ndarray, occ: np.ndarray,
           ao_budget: int = 8) -> dict:
    """Both routes plus their relative difference.  Route 1 is authoritative."""
    x1 = X_route1_getjk(mol, P)
    x2 = X_route2_mo(mol, C, occ, ao_budget=ao_budget)
    return {"X": x1, "X_route1": x1, "X_route2": x2,
            "X_rel_diff": abs(x1 - x2) / max(abs(x1), 1e-30)}


# --------------------------------------------------------------------------
# density integral I[rho_sigma] = int rho^{4/3}  via two independent grids
# --------------------------------------------------------------------------
_GRID_ROUTES = {
    "treutler_L5": (5, radi.treutler),
    "mura_knowles_L7": (7, radi.mura_knowles),
}


def _rho_on_grid(mol: gto.Mole, P: np.ndarray, coords: np.ndarray) -> np.ndarray:
    """rho(r) = sum_{mn} P_{mn} phi_m(r) phi_n(r).  Real AO basis + Hermitian P
    => only Re(P) contributes (P_I antisymmetric against symmetric phi_m phi_n)."""
    ao = numint.eval_ao(mol, coords, deriv=0)                # (ngrid, nao), real
    PR = np.asarray(P).real
    tmp = ao @ PR
    return np.einsum("gm,gm->g", tmp, ao)


def _I_one_grid(mol: gto.Mole, P: np.ndarray, level: int, radi_method):
    grids = gen_grid.Grids(mol)
    grids.level = level
    grids.radi_method = radi_method
    grids.build(with_non0tab=False)
    rho = _rho_on_grid(mol, P, grids.coords)
    neg = float(-rho[rho < 0].sum()) if np.any(rho < 0) else 0.0
    rho = np.clip(rho, 0.0, None)
    I = float(np.einsum("g,g->", grids.weights, rho ** (4.0 / 3.0)))
    return I, int(grids.weights.size), neg


def I_dual_grid(mol: gto.Mole, P: np.ndarray) -> dict:
    out = {}
    vals = {}
    neg_tot = 0.0
    for name, (lvl, rm) in _GRID_ROUTES.items():
        I, npts, neg = _I_one_grid(mol, P, lvl, rm)
        vals[name] = I
        out[f"I_{name}"] = I
        out[f"npts_{name}"] = npts
        neg_tot = max(neg_tot, neg)
    a, b = vals["treutler_L5"], vals["mura_knowles_L7"]
    out["I"] = b                                             # finer grid reported
    out["I_spread"] = abs(a - b) / max(abs(b), 1e-30)
    out["neg_rho_mass"] = neg_tot
    return out


# --------------------------------------------------------------------------
# gauge-invariant real-space ring invariant (broken time-reversal witness)
# --------------------------------------------------------------------------
_RING_MAG_FLOOR = 1e-9
_UNIT_PROBES = np.array([
    [1, 0, 0], [0, 1, 0], [0, 0, 1], [-1, 0, 0], [0, -1, 0], [0, 0, -1],
    [1, 1, 0], [1, 0, 1], [0, 1, 1], [1, 1, 1], [1, -1, 0], [0, 1, -1],
], dtype=float)


def ring_probe_points(mol: gto.Mole, cap: int = 22) -> np.ndarray:
    """Spatial probe points (Bohr): origin, unique atom centres, fixed unit
    probe directions, and half-step points off each centre for multi-centre
    systems.  Capped to keep the triple search cheap."""
    sites = np.asarray(mol.atom_coords())                    # Bohr
    uniq = []
    for s in sites:
        if not any(np.allclose(s, u) for u in uniq):
            uniq.append(s)
    uniq = np.asarray(uniq) if uniq else np.zeros((1, 3))
    pts = [np.zeros(3)] + [u for u in uniq] + [e for e in _UNIT_PROBES]
    if uniq.shape[0] > 1:
        for u in uniq:
            for e in _UNIT_PROBES[:6]:
                pts.append(u + 0.5 * e)
    out = []
    for p in pts:
        if not any(np.allclose(p, o) for o in out):
            out.append(p)
        if len(out) >= cap:
            break
    return np.array(out)


def realspace_ring(mol: gto.Mole, C: np.ndarray, occ: np.ndarray,
                   pts: np.ndarray = None):
    """Max normalized non-negative real-space ring invariant over distinct
    spatial triples of the reconstructed kernel gamma(x,y) = sum_i occ_i
    phi_i(x) conj(phi_i(y)), phi_i = sum_mu C_mu,i chi_mu.

        R(x,y,z) = |Im(gamma_xy gamma_yz gamma_zx)| / |gamma_xy gamma_yz gamma_zx| >= 0

    Triples whose smallest |gamma| factor is below _RING_MAG_FLOOR times the
    largest off-diagonal |gamma| are rejected (pure near-node roundoff).
    Returns (value, [x,y,z] witness or None, ring_product)."""
    if pts is None:
        pts = ring_probe_points(mol)
    pts = np.atleast_2d(np.asarray(pts, dtype=float))
    m = pts.shape[0]
    G = numint.eval_ao(mol, pts, deriv=0)                    # (m, nao) real
    V = G @ np.asarray(C, dtype=complex)                     # (m, nocc) orbitals
    Gam = (V * np.asarray(occ, dtype=float)) @ V.conj().T    # (m, m) kernel
    aGam = np.abs(Gam)
    idx = np.arange(m)
    off = aGam[~np.eye(m, dtype=bool)]
    floor = _RING_MAG_FLOOR * (float(off.max()) if off.size else 0.0)
    R = np.einsum("ij,jk,ki->ijk", Gam, Gam, Gam)
    aR = np.abs(R)
    with np.errstate(divide="ignore", invalid="ignore"):
        inv = np.where(aR > 1e-300, np.abs(R.imag) / np.where(aR > 1e-300, aR, 1.0), 0.0)
    gmin = np.minimum(np.minimum(aGam[:, :, None], aGam[None, :, :]), aGam.T[:, None, :])
    trustworthy = gmin > floor
    distinct = ((idx[:, None, None] != idx[None, :, None])
                & (idx[None, :, None] != idx[None, None, :])
                & (idx[:, None, None] != idx[None, None, :]))
    inv = np.where(distinct & trustworthy, inv, -1.0)
    flat = int(np.argmax(inv))
    i, j, k = np.unravel_index(flat, (m, m, m))
    if inv[i, j, k] < 0:
        return 0.0, None, 0j
    wit = [[float(c) for c in pts[t]] for t in (i, j, k)]
    return float(inv[i, j, k]), wit, complex(R[i, j, k])


class _DC:
    """Minimal exact Decimal complex number for the ring recomputation."""
    __slots__ = ("re", "im")

    def __init__(self, re=None, im=None):
        self.re = Decimal(0) if re is None else re
        self.im = Decimal(0) if im is None else im

    def __add__(self, o):
        return _DC(self.re + o.re, self.im + o.im)

    def __mul__(self, o):
        return _DC(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def conj(self):
        return _DC(self.re, -self.im)

    def abs(self):
        return (self.re * self.re + self.im * self.im).sqrt()


def realspace_ring_hp(mol: gto.Mole, C, occ, witness, prec: int = 60) -> float:
    """|Im(gamma_xy gamma_yz gamma_zx)| / |gamma_xy gamma_yz gamma_zx| in
    ``prec``-digit Decimal at the three saved spatial witness points, from the
    occupied natural orbitals (orbital form gamma = sum_i occ_i phi_i phi_i^*).

    Independent of the scan's binary64 numpy evaluation: the cancellation-prone
    complex triple-product arithmetic is carried in 60-digit Decimal.  AO
    amplitudes phi are PySCF analytic GTO values at binary64 precision (the same
    binary64 quadrature-input discipline the ratio/cube_test use)."""
    getcontext().prec = prec
    D = Decimal
    C = np.asarray(C, dtype=complex)
    occ = [D(repr(float(o))) for o in np.asarray(occ, dtype=float)]
    nocc = C.shape[1]
    pts = np.atleast_2d(np.asarray(witness, dtype=float))
    ao = numint.eval_ao(mol, pts, deriv=0)                   # (3, nao) binary64

    def phis(gi):
        row = ao[gi]
        out = []
        for i in range(nocc):
            acc = _DC()
            for mu in range(C.shape[0]):
                a = float(row[mu])
                if a == 0.0:
                    continue
                cmu = C[mu, i]
                da = D(repr(a))
                acc = acc + _DC(D(repr(float(cmu.real))) * da,
                                D(repr(float(cmu.imag))) * da)
            out.append(acc)
        return out

    pa, pb, pc = phis(0), phis(1), phis(2)

    def gamma(x, y):
        acc = _DC()
        for i in range(nocc):
            t = x[i] * y[i].conj()
            acc = acc + _DC(t.re * occ[i], t.im * occ[i])
        return acc

    R = gamma(pa, pb) * gamma(pb, pc) * gamma(pc, pa)
    den = R.abs()
    if den == 0:
        return 0.0
    return float(abs(R.im) / den)


# --------------------------------------------------------------------------
# full single-spin state evaluation
# --------------------------------------------------------------------------
def eval_state(mol: gto.Mole, C: np.ndarray, occ: np.ndarray, *,
               want_ring: bool, ao_budget: int = 8,
               want_direct: bool = False) -> dict:
    """Evaluate one single-spin natural-orbital state (C, occ).  P is rebuilt
    from the natural orbitals so the serialized (C, occ) fully determine every
    reported quantity."""
    C = np.asarray(C, dtype=complex)
    occ = np.asarray(occ, dtype=float)
    P = (C * occ) @ C.conj().T
    S = mol.intor("int1e_ovlp")
    rec = {}
    rec["N_sigma"] = float(np.real(np.einsum("ij,ji->", P, S)))
    rec["occ_min"] = float(occ.min()) if occ.size else 0.0
    rec["occ_max"] = float(occ.max()) if occ.size else 0.0
    rec["hermiticity"] = float(np.max(np.abs(P - P.conj().T)))
    rec.update(X_dual(mol, P, C, occ, ao_budget=ao_budget))
    if want_direct:
        xd = X_direct(mol, P)
        rec["X_direct"] = xd
        rec["X_direct_rel_diff"] = abs(rec["X"] - xd) / max(abs(xd), 1e-30)
    rec.update(I_dual_grid(mol, P))
    rec["ratio"] = rec["X"] / rec["I"] if rec["I"] > 0 else float("nan")
    rec["cube_test"] = cube_test(rec["ratio"]) if math.isfinite(rec["ratio"]) else None
    rec["margin_C_PS"] = C_PS - rec["ratio"]
    rec["margin_C_1"] = C_1_REF - rec["ratio"]
    rec["verdict"] = verdict_for_ratio(rec["ratio"]) if math.isfinite(rec["ratio"]) else "GATE_FAILED"
    val, wit, _ = realspace_ring(mol, C, occ) if want_ring else (0.0, None, 0j)
    rec["ring_invariant"] = float(val)
    rec["ring_witness"] = wit
    rec["genuinely_complex"] = bool(val > 1e-6)
    rec["ring_hp_decimal"] = None
    rec["ring_hp_rel_dev"] = None
    if rec["genuinely_complex"] and wit is not None:
        hp = realspace_ring_hp(mol, C, occ, wit)
        rec["ring_hp_decimal"] = float(hp)
        rec["ring_hp_rel_dev"] = abs(hp - val) / max(abs(val), 1e-30)
    return rec
