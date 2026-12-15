"""WP-5D-1 full calibrated PySCF 2.15.1 real-3D single-spin Perdew--Sun scan.

Builds >= 200 distinct verified physical single-spin states across five axes
(basis convergence; 1st-3rd row atoms/ions/spins; bond dissociation curves;
fractional-occupation natural orbitals; complex broken-TRS states), evaluates
each with the dual-route exchange X, dual-grid denominator I, physical-validity
and gauge-invariant ring checks from ps_core, deduplicates coincident physical
1-RDMs (e.g. closed-shell alpha == beta), and writes strict RFC 8259
scan_results.json with every raw C_PS exceedance preserved verbatim.

Run:
    OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2 \
    PYTHONDONTWRITEBYTECODE=1 python -B ps_scan.py
"""
from __future__ import annotations

import argparse
import math
import time
from pathlib import Path

import numpy as np
from pyscf import gto, scf, mcscf, mp, fci

import ps_core as core

HERE = Path(__file__).resolve().parent
OUT = HERE / "scan_results.json"
DIRECT_NAO_MAX = 30          # also run the dense int2e X self-check below this
SMALL_NAO = 40               # single-block Route-2 budget threshold
TARGET_DISTINCT = 200

A1_BASES = ["cc-pvdz", "aug-cc-pvtz", "aug-cc-pvqz", "aug-cc-pv5z"]
LI_BASES = ["cc-pvdz", "aug-cc-pvtz", "aug-cc-pvqz", "cc-pv5z"]   # no Li/aug-cc-pv5z
LI_ABSENT = "Li/aug-cc-pv5z: absent_in_pyscf_2_15_1"


# --------------------------------------------------------------------------
# builders: each returns (mol, P_sigma, meta); the harness takes natural
# orbitals (C, occ) = natorb(S, P) for a uniform serialization + dual route.
# --------------------------------------------------------------------------
def _mol(atom, basis, charge, spin):
    return gto.M(atom=atom, basis=basis, charge=charge, spin=spin, verbose=0)


def uhf_state(atom, basis, spin, charge=0, channel="a"):
    mol = _mol(atom, basis, charge, spin)
    mf = scf.UHF(mol)
    mf.max_cycle = 300
    mf.kernel()
    if not mf.converged:
        raise RuntimeError("UHF not converged")
    dm = mf.make_rdm1()
    P = dm[0] if channel == "a" else dm[1]
    nelec = mol.nelec
    target = float(nelec[0] if channel == "a" else nelec[1])
    if target < 1e-8:
        raise RuntimeError("empty spin channel")
    return mol, np.asarray(P), dict(method="UHF", spin_channel=channel,
                                    e_tot=float(mf.e_tot), converged=bool(mf.converged),
                                    target_N_sigma=target, state_origin="molecular_scf_channel")


def casscf_natorb_state(atom, basis, spin, ncas, nelecas, charge=0, channel="a"):
    mol = _mol(atom, basis, charge, spin)
    mf = scf.RHF(mol) if spin == 0 else scf.ROHF(mol)
    mf.max_cycle = 300
    mf.kernel()
    if not mf.converged:
        raise RuntimeError("SCF not converged")
    mc = mcscf.CASSCF(mf, ncas, nelecas)
    mc.max_cycle_macro = 80
    mc.kernel()
    if not mc.converged:
        raise RuntimeError("CASSCF not converged")
    dma, dmb = mc.make_rdm1s()
    P = dma if channel == "a" else dmb
    target = float(mol.nelec[0] if channel == "a" else mol.nelec[1])
    return mol, np.asarray(P), dict(method=f"CASSCF({nelecas},{ncas})",
                                    spin_channel=channel, e_tot=float(mc.e_tot),
                                    converged=bool(mc.converged), target_N_sigma=target,
                                    state_origin="molecular_scf_channel")


def mp2_natorb_state(atom, basis, charge=0, channel="a"):
    """Closed-shell RHF+MP2 relaxed single-spin AO 1-RDM.  MP2 densities are not
    strictly N-representable; occupation bounds are reported downstream."""
    mol = _mol(atom, basis, charge, 0)
    mf = scf.RHF(mol)
    mf.max_cycle = 300
    mf.kernel()
    if not mf.converged:
        raise RuntimeError("RHF not converged")
    pt = mp.MP2(mf)
    pt.kernel()
    dm_mo = pt.make_rdm1()
    C = mf.mo_coeff
    P = 0.5 * (C @ dm_mo @ C.T)                 # single spin channel
    target = float(mol.nelec[0])                # closed shell: N_alpha = N/2
    return mol, np.asarray(P), dict(method="MP2-natorb", spin_channel=channel,
                                    e_tot=float(mf.e_tot + pt.e_corr), converged=bool(mf.converged),
                                    target_N_sigma=target, state_origin="molecular_scf_channel")


def fci_natorb_state(atom, basis, charge=0, spin=0, channel="a"):
    mol = _mol(atom, basis, charge, spin)
    mf = scf.RHF(mol) if spin == 0 else scf.ROHF(mol)
    mf.kernel()
    if not mf.converged:
        raise RuntimeError("SCF not converged")
    cis = fci.FCI(mf)
    cis.kernel()
    fci_conv = bool(getattr(cis, "converged", True))
    if not fci_conv:
        raise RuntimeError("FCI not converged")
    dm1a, dm1b = cis.make_rdm1s(cis.ci, mf.mo_coeff.shape[1], mol.nelec)
    dm_mo = dm1a if channel == "a" else dm1b
    C = mf.mo_coeff
    P = C @ dm_mo @ C.T
    target = float(mol.nelec[0] if channel == "a" else mol.nelec[1])
    return mol, np.asarray(P), dict(method="FCI-natorb", spin_channel=channel,
                                    e_tot=float(cis.e_tot), converged=bool(mf.converged and fci_conv),
                                    target_N_sigma=target, state_origin="molecular_scf_channel")


# --------------------------------------------------------------------------
# genuinely complex (broken time-reversal) single-spin 1-RDMs
# --------------------------------------------------------------------------
W3 = np.exp(2j * np.pi / 3.0)


def _orthonorm(cols, S):
    M = cols.conj().T @ S @ cols
    return cols @ core.mat_pow(M, -0.5)


def _ao_idx(mol, sub):
    return [i for i, l in enumerate(mol.ao_labels()) if sub in l][0]


def _ao_unit(mol, S, sub):
    v = np.zeros(mol.nao, complex)
    v[_ao_idx(mol, sub)] = 1.0
    return v / np.sqrt((v.conj() @ S @ v).real)


def _constructed_meta(method, ncols, conj, converged=True):
    lab = method + ("_minus" if conj else "")
    return dict(method=lab, spin_channel="a", e_tot=None, converged=bool(converged),
                target_N_sigma=float(ncols), state_origin="constructed_complex_1rdm")


def _s_core_cols(mol, Ca):
    """Project UHF 1s/2s MOs onto the spherical s-AO subspace so open-shell
    atoms (B, C, O, F) do not pick up orientation-dependent 2s-3d quadrupole
    mixing across runs; p_+ and p_- then become exact time-reversal conjugates."""
    s_idx = [i for i, l in enumerate(mol.ao_labels()) if l.split()[2].endswith("s")]
    cols = []
    for k in (0, 1):
        v = np.zeros(mol.nao, complex)
        v[s_idx] = Ca[s_idx, k]
        cols.append(v)
    return cols


def complex_pplus(sym, basis, spin, extra_pz=False, charge=0, conj=False):
    """Occupy s-projected UHF core {1s,2s} (+ optional real 2pz) plus the
    complex orbital p_+ = (2px + i 2py)/sqrt(2) (or its time-reversed conjugate
    p_- if conj); leave the opposite orbital empty.  Rank >= 3 so the
    gauge-invariant 3-point ring invariant is non-zero; deterministic."""
    mol = _mol(f"{sym} 0 0 0", basis, charge, spin)
    mf = scf.UHF(mol)
    mf.kernel()
    if not mf.converged:
        raise RuntimeError("UHF core not converged")
    Ca = mf.mo_coeff[0]
    S = mol.intor("int1e_ovlp")
    raw = np.zeros(mol.nao, complex)
    raw[_ao_idx(mol, "2px")] = 1.0
    raw[_ao_idx(mol, "2py")] = 1.0j
    vpp = raw / np.sqrt((raw.conj() @ S @ raw).real)
    cols = _s_core_cols(mol, Ca)
    if extra_pz:
        cols.append(_ao_unit(mol, S, "2pz"))
    cols.append(vpp)
    C = _orthonorm(np.stack(cols, axis=1), S)
    P = C @ C.conj().T
    if conj:
        P = P.conj()
    return mol, P, _constructed_meta("complex-p_plus", len(cols), conj, converged=bool(mf.converged))


def complex_dplus(sym, basis, spin, charge=0, conj=False):
    """Core {1s, 2s, 2pz} plus complex d_+ = (3dxy + i 3dx2-y2)/sqrt(2).  The core
    is built from DETERMINISTIC explicit AO Cartesian functions (1s/2s/2pz
    projected and S-orthonormalized), never from arbitrarily oriented degenerate
    UHF p/d virtuals, so the state is reproducible across runs (P2-1).  Rank-4."""
    mol = _mol(f"{sym} 0 0 0", basis, charge, spin)
    mf = scf.UHF(mol)
    mf.kernel()
    if not mf.converged:
        raise RuntimeError("UHF core not converged")
    S = mol.intor("int1e_ovlp")
    raw = np.zeros(mol.nao, complex)
    raw[_ao_idx(mol, "3dxy")] = 1.0
    raw[_ao_idx(mol, "3dx2-y2")] = 1.0j
    vd = raw / np.sqrt((raw.conj() @ S @ raw).real)
    cols = [_ao_unit(mol, S, "1s"), _ao_unit(mol, S, "2s"), _ao_unit(mol, S, "2pz"), vd]
    C = _orthonorm(np.stack(cols, axis=1), S)
    P = C @ C.conj().T
    if conj:
        P = P.conj()
    return mol, P, _constructed_meta("complex-d_plus", len(cols), conj, converged=bool(mf.converged))


def complex_hn_ring(n, R, basis, charge=1, spin=0):
    """Equilateral H_n ring: occupy the totally symmetric real orbital a and the
    complex rotating orbital e_+ = sum_k w^k s_k / sqrt(n) (w = exp(2 pi i / n)).
    Rank-2 genuinely complex single-spin 1-RDM (uniform-field / Peierls phase)."""
    ang = np.array([2 * np.pi * k / n for k in range(n)])
    atoms = "; ".join(f"H {R*np.cos(a):.10f} {R*np.sin(a):.10f} 0.0" for a in ang)
    mol = _mol(atoms, basis, charge, spin)
    S = mol.intor("int1e_ovlp")
    Shi = core.mat_pow(S, -0.5)
    nao = mol.nao
    # site s-function index per atom (first AO on each atom)
    aoslice = mol.aoslice_by_atom()
    s_idx = [int(aoslice[k, 2]) for k in range(n)]
    def site_vec(weights):
        v = np.zeros(nao, complex)
        for k, wk in zip(s_idx, weights):
            v[k] = wk
        return v
    w = np.exp(2j * np.pi / n)
    a = site_vec(np.ones(n) / np.sqrt(n))
    ep = site_vec(np.array([w ** k for k in range(n)]) / np.sqrt(n))
    # symmetric orthonormalize in the AO metric (project to orthonormal pair)
    cols = np.stack([Shi @ (S @ a), Shi @ (S @ ep)], axis=1)
    C = _orthonorm(cols.astype(complex), S)
    P = C @ C.conj().T
    return mol, P, _constructed_meta(f"complex-e_plus-H{n}-ring", 2, False, converged=True)


def complex_field_mo(sym, basis, spin, charge=0, t_frac=0.35):
    """Complex-MO (finite-field / London-orbital style) state: occupy UHF core
    {1s,2s} plus a complex mixture cos(t) 2px + i sin(t) 2py (t = t_frac*pi),
    giving a rank-3 broken-TRS 1-RDM distinct from the balanced p_+."""
    mol = _mol(f"{sym} 0 0 0", basis, charge, spin)
    mf = scf.UHF(mol)
    mf.kernel()
    if not mf.converged:
        raise RuntimeError("UHF core not converged")
    Ca = mf.mo_coeff[0]
    S = mol.intor("int1e_ovlp")
    t = t_frac * np.pi
    raw = np.zeros(mol.nao, complex)
    raw[_ao_idx(mol, "2px")] = np.cos(t)
    raw[_ao_idx(mol, "2py")] = 1.0j * np.sin(t)
    v = raw / np.sqrt((raw.conj() @ S @ raw).real)
    cols = np.stack(_s_core_cols(mol, Ca) + [v], axis=1)
    C = _orthonorm(cols, S)
    P = C @ C.conj().T
    return mol, P, _constructed_meta("complex-field-MO", 3, False, converged=bool(mf.converged))


# --------------------------------------------------------------------------
# registry: (axis, label, params, builder, want_ring)
# --------------------------------------------------------------------------
def build_registry():
    reg = []

    def add(axis, label, params, fn, want_ring=False):
        reg.append((axis, label, params, fn, want_ring))

    # ---- Axis 1: basis-set convergence for the high-ratio low-Z maximizers ----
    for b in A1_BASES:
        add("A1", f"H_{b}", f"basis={b}",
            lambda b=b: uhf_state("H 0 0 0", b, 1, 0, "a"))
        add("A1", f"He_{b}", f"basis={b}",
            lambda b=b: uhf_state("He 0 0 0", b, 0, 0, "a"))
        add("A1", f"H2_{b}", f"basis={b},R=0.74",
            lambda b=b: uhf_state("H 0 0 0; H 0 0 0.74", b, 0, 0, "a"))
    for b in LI_BASES:
        add("A1", f"Li_{b}", f"basis={b}",
            lambda b=b: uhf_state("Li 0 0 0", b, 1, 0, "a"))

    # ---- Axis 2: 1st-3rd row atoms, ions, spins, both channels ----
    atoms = [("H", 1), ("He", 0), ("Li", 1), ("Be", 0), ("B", 1), ("C", 2),
             ("N", 3), ("O", 2), ("F", 1), ("Ne", 0), ("Na", 1), ("Mg", 0),
             ("Al", 1), ("Si", 2), ("P", 3), ("S", 2), ("Cl", 1), ("Ar", 0)]
    for b in ("cc-pvdz", "aug-cc-pvdz"):
        for sym, sp in atoms:
            for ch in ("a", "b"):
                add("A2", f"atom_{sym}_{ch}_{b}", f"{sym},basis={b},spin={sp},chan={ch}",
                    lambda s=sym, p=sp, b=b, ch=ch: uhf_state(f"{s} 0 0 0", b, p, 0, ch))
    cations = [("Li", 0, 1), ("Be", 1, 1), ("B", 0, 1), ("C", 1, 1), ("N", 2, 1),
               ("O", 3, 1), ("F", 2, 1), ("Ne", 1, 1), ("Na", 0, 1), ("Mg", 1, 1),
               ("Al", 0, 1), ("Si", 1, 1)]
    for sym, sp, cg in cations:
        for ch in ("a", "b"):
            add("A2", f"cation_{sym}+_{ch}", f"{sym}+,spin={sp},chan={ch}",
                lambda s=sym, p=sp, cg=cg, ch=ch: uhf_state(f"{s} 0 0 0", "cc-pvdz", p, cg, ch))
    anions = [("H", 0, -1), ("Li", 0, -1), ("C", 3, -1), ("O", 1, -1),
              ("F", 0, -1), ("Na", 0, -1), ("Cl", 0, -1)]
    for sym, sp, cg in anions:
        for ch in ("a", "b"):
            add("A2", f"anion_{sym}-_{ch}", f"{sym}-,spin={sp},chan={ch}",
                lambda s=sym, p=sp, cg=cg, ch=ch: uhf_state(f"{s} 0 0 0", "aug-cc-pvdz", p, cg, ch))

    # ---- Axis 3: fine bond-dissociation curves (UHF alpha channel) ----
    diss = {
        "H2": ("H 0 0 0; H 0 0 {R}", 0, 0, [0.5, 0.55, 0.6, 0.65, 0.7, 0.74, 0.8, 0.9,
                                            1.0, 1.1, 1.25, 1.4, 1.6, 1.8, 2.0, 2.2, 2.5,
                                            2.8, 3.2, 3.6, 4.0, 5.0]),
        "H2+": ("H 0 0 0; H 0 0 {R}", 1, 1, [0.8, 1.0, 1.06, 1.2, 1.4, 1.7, 2.0, 2.6, 3.2, 4.0]),
        "N2": ("N 0 0 0; N 0 0 {R}", 0, 0, [0.9, 1.0, 1.098, 1.2, 1.4, 1.7, 2.1, 2.6, 3.2, 4.0]),
        "F2": ("F 0 0 0; F 0 0 {R}", 0, 0, [1.2, 1.3, 1.412, 1.5, 1.6, 1.9, 2.3, 2.8, 3.5]),
        "LiH": ("Li 0 0 0; H 0 0 {R}", 0, 0, [1.0, 1.2, 1.4, 1.595, 1.8, 2.0, 2.2, 2.8, 3.5]),
        "C2": ("C 0 0 0; C 0 0 {R}", 0, 0, [1.1, 1.242, 1.4, 1.6, 1.7, 2.1, 2.6, 3.2]),
        "Be2": ("Be 0 0 0; Be 0 0 {R}", 0, 0, [2.0, 2.45, 2.7, 3.0, 3.5, 4.5, 5.5]),
    }
    for mname, (tmpl, cg, sp, Rs) in diss.items():
        for R in Rs:
            geo = tmpl.format(R=R)
            add("A3", f"{mname}_R{R}", f"{mname},R={R}",
                lambda g=geo, cg=cg, sp=sp: uhf_state(g, "cc-pvdz", sp, cg, "a"))

    # ---- Axis 4: fractional-occupation natural orbitals (CASSCF/MP2/FCI) ----
    for R in [0.74, 1.4, 2.0, 3.0, 4.0]:
        add("A4", f"H2_casscf22_R{R}", f"H2,CASSCF(2,2),R={R}",
            lambda R=R: casscf_natorb_state(f"H 0 0 0; H 0 0 {R}", "cc-pvdz", 0, 2, 2))
    for R in [1.4, 2.5, 3.5]:
        add("A4", f"H2_fci_R{R}", f"H2,FCI,R={R}",
            lambda R=R: fci_natorb_state(f"H 0 0 0; H 0 0 {R}", "cc-pvdz", 0, 0))
    for R in [1.098, 1.3, 1.6, 2.1]:
        add("A4", f"N2_mp2_R{R}", f"N2,MP2,R={R}",
            lambda R=R: mp2_natorb_state(f"N 0 0 0; N 0 0 {R}", "cc-pvdz"))
    for R in [1.412, 1.7, 2.2]:
        add("A4", f"F2_mp2_R{R}", f"F2,MP2,R={R}",
            lambda R=R: mp2_natorb_state(f"F 0 0 0; F 0 0 {R}", "cc-pvdz"))
    for R in [1.595, 2.2, 3.0]:
        add("A4", f"LiH_mp2_R{R}", f"LiH,MP2,R={R}",
            lambda R=R: mp2_natorb_state(f"Li 0 0 0; H 0 0 {R}", "cc-pvdz"))
    for R in [1.242, 1.6, 2.2]:
        add("A4", f"C2_mp2_R{R}", f"C2,MP2,R={R}",
            lambda R=R: mp2_natorb_state(f"C 0 0 0; C 0 0 {R}", "cc-pvdz"))
    for R in [1.6, 2.0]:
        add("A4", f"Be2_mp2_R{R}", f"Be2,MP2,R={R}",
            lambda R=R: mp2_natorb_state(f"Be 0 0 0; Be 0 0 {R}", "cc-pvdz"))
    for R in [1.0, 1.5, 2.0]:
        add("A4", f"HF_mp2_R{R}", f"HF,MP2,R={R}",
            lambda R=R: mp2_natorb_state(f"H 0 0 0; F 0 0 {R}", "cc-pvdz"))
    add("A4", "C_casscf44", "C,CASSCF(4,4)",
        lambda: casscf_natorb_state("C 0 0 0", "cc-pvdz", 2, 4, (3, 1)))
    add("A4", "O_casscf44", "O,CASSCF(4,4)",
        lambda: casscf_natorb_state("O 0 0 0", "cc-pvdz", 2, 4, (4, 2)))
    add("A4", "LiH_fci_sto3g", "LiH,FCI,R=1.595",
        lambda: fci_natorb_state("Li 0 0 0; H 0 0 1.595", "sto-3g", 0, 0))
    for R in [1.098, 1.6]:
        add("A4", f"N2_casscf66_R{R}", f"N2,CASSCF(6,6),R={R}",
            lambda R=R: casscf_natorb_state(f"N 0 0 0; N 0 0 {R}", "cc-pvdz", 0, 6, 6))

    # ---- Axis 5: complex broken-TRS states (p_+/p_-, d_+/d_-, field-MO, rings) ----
    # p_+ and its time-reversed conjugate p_- are genuinely distinct (opposite
    # circulation): same ratio, opposite angular momentum, conj(P) != P.
    for sym, sp in [("B", 1), ("C", 2), ("N", 3), ("O", 2), ("F", 1), ("Ne", 0)]:
        for cj in (False, True):
            tag = "p_minus" if cj else "p_plus"
            add("A5", f"complex_{sym}_{tag}", f"{sym},{tag}",
                lambda s=sym, p=sp, cj=cj: complex_pplus(s, "cc-pvdz", p, False, conj=cj), want_ring=True)
        add("A5", f"complex_{sym}_pplus_pz", f"{sym},p_+,+pz",
            lambda s=sym, p=sp: complex_pplus(s, "cc-pvdz", p, True), want_ring=True)
    for sym, sp in [("C", 2), ("O", 2), ("Si", 2), ("S", 2), ("Ne", 0)]:
        for cj in (False, True):
            tag = "d_minus" if cj else "d_plus"
            add("A5", f"complex_{sym}_{tag}", f"{sym},{tag}",
                lambda s=sym, p=sp, cj=cj: complex_dplus(s, "cc-pvdz", p, conj=cj), want_ring=True)
    for sym, sp in [("C", 2), ("O", 2), ("N", 3)]:
        for tf in (0.15, 0.35, 0.45):
            add("A5", f"complex_{sym}_field_t{tf}", f"{sym},field-MO,t={tf}pi",
                lambda s=sym, p=sp, tf=tf: complex_field_mo(s, "cc-pvdz", p, t_frac=tf), want_ring=True)
    for R in [0.9, 1.0, 1.1, 1.2, 1.4, 1.5]:
        add("A5", f"complex_H3ring_R{R}", f"H3-ring,R={R}",
            lambda R=R: complex_hn_ring(3, R, "sto-3g", charge=1, spin=0), want_ring=True)
    for R in [1.0, 1.2, 1.4, 1.8, 2.0]:
        add("A5", f"complex_H4ring_R{R}", f"H4-ring,R={R}",
            lambda R=R: complex_hn_ring(4, R, "sto-3g", charge=2, spin=0), want_ring=True)
    for R in [1.0, 1.3]:
        add("A5", f"complex_H6ring_R{R}", f"H6-ring,R={R}",
            lambda R=R: complex_hn_ring(6, R, "sto-3g", charge=4, spin=0), want_ring=True)
    add("A5", "complex_H3ring_dz", "H3-ring,R=1.0,cc-pvdz",
        lambda: complex_hn_ring(3, 1.0, "cc-pvdz", charge=1, spin=0), want_ring=True)
    return reg


def _mol_signature(mol):
    """Serializable parameters that let the gate rebuild mol exactly."""
    return dict(
        atom=mol.atom if isinstance(mol.atom, str) else gto.mole.tostring(mol._atom),
        basis=str(mol.basis) if isinstance(mol.basis, str) else "custom",
        charge=int(mol.charge), spin=int(mol.spin), cart=bool(mol.cart),
    )


def _row_from(axis, label, params, mol, C, occ, meta, rec):
    row = dict(axis=axis, label=label, params=params)
    row.update(_mol_signature(mol))
    row["method"] = meta.get("method")
    row["spin_channel"] = meta.get("spin_channel")
    row["e_tot"] = meta.get("e_tot")
    row["converged"] = bool(meta.get("converged"))
    row["nao"] = int(mol.nao)
    row["nocc"] = int(C.shape[1])
    row["target_N_sigma"] = float(meta.get("target_N_sigma"))
    row["state_origin"] = meta.get("state_origin")
    row.update(rec)
    # serialized occupied natural orbitals (gate reconstructs P = C diag(occ) C^H)
    row["occ"] = [float(x) for x in np.asarray(occ, dtype=float)]
    row["orb_coeff_re"] = np.asarray(C, dtype=complex).real.tolist()
    row["orb_coeff_im"] = np.asarray(C, dtype=complex).imag.tolist()
    return core.clean_for_json(row)


def _raw_exceed(rec) -> bool:
    ratio = rec.get("ratio")
    cube = rec.get("cube_test")
    hit_r = core._is_finite_num(ratio) and (float(ratio) >= core.C_PS or core.exceeds_ps(float(ratio)))
    hit_c = core._is_finite_num(cube) and float(cube) > 0.0
    return bool(hit_r or hit_c)


def run_calibration():
    out = {}
    rows = []
    for alpha in (0.5, 3.0, 40.0):
        mol = gto.M(atom="H 0 0 0", basis={"H": [[0, [alpha, 1.0]]]}, spin=1, verbose=0)
        S = mol.intor("int1e_ovlp")
        P = np.array([[1.0 / S[0, 0]]])
        C, occ = core.natorb(S, P)
        r = core.eval_state(mol, C, occ, want_ring=False, want_direct=True)
        rows.append(dict(alpha=alpha, ratio=r["ratio"],
                         abs_err=abs(r["ratio"] - core.CAL_GAUSSIAN),
                         X_rel_diff=r["X_rel_diff"],
                         X_direct_rel_diff=r["X_direct_rel_diff"],
                         I_spread=r["I_spread"]))
    out["gaussian_primitive"] = dict(
        exact_ratio=core.CAL_GAUSSIAN, formula="2^(-1/2) * (4/3)^(3/2)",
        max_abs_err=max(x["abs_err"] for x in rows), tol=1e-10,
        passed=max(x["abs_err"] for x in rows) < 1e-10, rows=rows)
    mol = gto.M(atom="H 0 0 0", basis="aug-cc-pv5z", spin=1, verbose=0)
    mf = scf.UHF(mol)
    mf.kernel()
    S = mol.intor("int1e_ovlp")
    C, occ = core.natorb(S, mf.make_rdm1()[0])
    r = core.eval_state(mol, C, occ, want_ring=False)
    out["hydrogen_1s_slater"] = dict(
        exact_ratio=core.CAL_H_SLATER, formula="(20/27) * pi^(1/3)", exact_X=5.0 / 16.0,
        X_numeric=r["X"], ratio_numeric=r["ratio"],
        abs_err=abs(r["ratio"] - core.CAL_H_SLATER), tol=1e-4,
        passed=abs(r["ratio"] - core.CAL_H_SLATER) < 1e-4, basis="aug-cc-pV5Z",
        X_rel_diff=r["X_rel_diff"], I_spread=r["I_spread"])
    out["decimal_cube_test"] = dict(
        C_PS=core.C_PS, C_Dirac=core.C_DIRAC, C_1_ref=core.C_1_REF,
        formula="32*pi*1000^3*r^3 - 81*1174^3  (>0 <=> r>C_PS)",
        at_C_PS=core.cube_test(core.C_PS),
        at_C_PS_minus_1e_9=core.cube_test(core.C_PS - 1e-9),
        at_C_PS_plus_1e_9=core.cube_test(core.C_PS + 1e-9))
    out["all_pass"] = bool(out["gaussian_primitive"]["passed"]
                           and out["hydrogen_1s_slater"]["passed"])
    return core.clean_for_json(out)


def run_scan():
    rows = []
    seen = {}
    n_dup = 0
    failures = []
    for axis, label, params, fn, want_ring in build_registry():
        t0 = time.time()
        try:
            mol, P, meta = fn()
            S = mol.intor("int1e_ovlp")
            C, occ = core.natorb(S, P)
            fp = core.state_fingerprint(_mol_signature(mol)["atom"], str(mol.basis),
                                        mol.charge, mol.spin, C, occ, cart=bool(mol.cart))
            if fp in seen:
                n_dup += 1
                continue
            budget = int(mol.nao) if mol.nao <= SMALL_NAO else 8
            rec = core.eval_state(mol, C, occ, want_ring=want_ring, ao_budget=budget,
                                  want_direct=(mol.nao <= DIRECT_NAO_MAX))
            seen[fp] = (axis, label, params)
            row = _row_from(axis, label, params, mol, C, occ, meta, rec)
            rows.append(row)
            dt = time.time() - t0
            rr = rec.get("ratio")
            print(core.scrub_path(
                  f"[{dt:6.2f}s] {axis} {label:30s} ratio="
                  f"{rr if rr is None else round(rr, 6)!s:>10}  {rec.get('verdict')}"
                  + ("  *COMPLEX*" if rec.get("genuinely_complex") else "")), flush=True)
        except Exception as exc:   # construction failures are recorded, never counted
            failures.append(dict(axis=axis, label=label, params=params,
                                 error=f"{type(exc).__name__}: {str(exc)[:160]}"))
            print(core.scrub_path(f"[fail ] {axis} {label:30s} {type(exc).__name__}: {str(exc)[:80]}"), flush=True)
    return rows, n_dup, failures


def summarize(rows):
    ok = [r for r in rows if core._is_finite_num(r.get("ratio"))]
    ratios = sorted(((float(r["ratio"]), f"{r['axis']} {r['label']} {r['params']}")
                     for r in ok), reverse=True)
    complexers = [r for r in rows if r.get("genuinely_complex")]
    xrd = [float(r["X_rel_diff"]) for r in ok if core._is_finite_num(r.get("X_rel_diff"))]
    spreads = [float(r["I_spread"]) for r in ok if core._is_finite_num(r.get("I_spread"))]
    occ_viol = [f"{r['axis']} {r['label']}" for r in ok
                if r.get("occ_min", 0.0) < -1e-6 or r.get("occ_max", 0.0) > 1.0 + 1e-6]
    hp_dev = [float(r["ring_hp_rel_dev"]) for r in complexers
              if core._is_finite_num(r.get("ring_hp_rel_dev"))]
    by_axis = {}
    for r in rows:
        by_axis[r["axis"]] = by_axis.get(r["axis"], 0) + 1
    any_exceed = any(_raw_exceed(r) for r in rows)
    return dict(
        n_distinct_states=len(rows), n_distinct_by_axis=by_axis, n_ok=len(ok),
        target_distinct=TARGET_DISTINCT, meets_target=len(rows) >= TARGET_DISTINCT,
        highest_ratio=ratios[0][0] if ratios else None,
        highest_ratio_label=ratios[0][1] if ratios else None,
        top10_ratios=[dict(label=l, ratio=v) for v, l in ratios[:10]],
        C_PS=core.C_PS, C_1_ref=core.C_1_REF,
        margin_highest_to_C_PS=(core.C_PS - ratios[0][0]) if ratios else None,
        margin_highest_to_C_1=(core.C_1_REF - ratios[0][0]) if ratios else None,
        any_ratio_exceeds_C_PS=any_exceed,
        overall_verdict=("CANDIDATE_REQUIRES_VERIFICATION" if any_exceed
                         else "NO_EXCEEDANCE_ALL_BELOW_C_PS"),
        max_X_rel_diff=max(xrd) if xrd else None,
        max_I_spread=max(spreads) if spreads else None,
        n_genuinely_complex=len(complexers),
        max_ring_hp_rel_dev=max(hp_dev) if hp_dev else None,
        occupation_bound_violations=occ_viol)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default=str(OUT))
    args = ap.parse_args()
    t0 = time.time()
    cal = run_calibration()
    print(f"--- calibration all_pass={cal['all_pass']}; screening states ---", flush=True)
    rows, n_dup, failures = run_scan()
    summary = summarize(rows)
    raw_exc = [core._json_safe(dict(axis=r["axis"], label=r["label"], params=r["params"],
                                    ratio=core._normalize_raw_scalar(r.get("ratio")),
                                    cube_test=core._normalize_raw_scalar(r.get("cube_test"))))
               for r in rows if _raw_exceed(r)]
    doc = dict(
        work_package="WP-5D-1",
        title="PySCF 2.15.1 calibrated real-3D single-spin Perdew-Sun exchange scan",
        schema_version="5d1.1",
        quantities=dict(
            X="1/2 sum (ml|nk) P_mn conj(P)_lk  (get_jk real+antisym vs chunked MO)",
            I="int rho_sigma^{4/3} dx  (treutler-L5 vs mura_knowles-L7)",
            ratio="X/I", bound="C_PS = (1174/1000)*(3/4)*(6/pi)^{1/3}"),
        constants=dict(C_PS=core.C_PS, C_Dirac=core.C_DIRAC, C_1_ref=core.C_1_REF,
                       cube_test="32*pi*1000^3*r^3 - 81*1174^3 (60-digit Decimal; >0 <=> r>C_PS)"),
        verdict_discipline=("ratio>=C_PS => CANDIDATE_REQUIRES_VERIFICATION; never "
                            "COUNTEREXAMPLE without independent dual route + 60-digit "
                            "Decimal cube_test + external exact certification"),
        env=dict(pyscf="2.15.1", threads=2, device="cpu"),
        basis_matrix=dict(axis1_HHeH2=A1_BASES, axis1_Li=LI_BASES, notes=[LI_ABSENT]),
        tolerances=dict(X_rel_diff=1e-6, I_spread=1e-5, hermiticity=1e-10,
                        trace=1e-6, occupation=1e-8, ring_gate=1e-6, ring_hp_decimal=1e-9),
        calibration=cal,
        n_states=len(rows),
        n_duplicate_records=n_dup,
        n_construction_failures=len(failures),
        construction_failures=failures,
        summary=summary,
        raw_exceedances=raw_exc,
        rows=rows,
        total_runtime_s=round(time.time() - t0, 2),
    )
    core.dump_json_strict(core.clean_for_json(doc), args.out)
    print(f"\nwrote {Path(args.out).name}: {len(rows)} distinct states "
          f"({n_dup} dup, {len(failures)} failed) in {doc['total_runtime_s']}s")
    print(f"highest ratio={summary['highest_ratio']} [{summary['highest_ratio_label']}]  "
          f"verdict={summary['overall_verdict']}  meets_target={summary['meets_target']}")


if __name__ == "__main__":
    main()
