"""Builders for the Probe 5D-0 pilot: real 3D quantum-chemistry single-spin
1-RDMs (atoms, stretched molecules, correlated/fractional natural orbitals,
genuinely complex broken-TRS states).  Each builder returns (mol, P_sigma).
"""
from __future__ import annotations

import numpy as np
from pyscf import gto, scf, mcscf, mp

import ps_core as core

W = np.exp(2j * np.pi / 3.0)


def _orthonorm(cols: np.ndarray, S: np.ndarray) -> np.ndarray:
    M = cols.conj().T @ S @ cols
    return cols @ core._mat_pow(M, -0.5)


def _ao(sym: str, label_sub: str, mol: gto.Mole) -> int:
    lab = mol.ao_labels()
    return [i for i, l in enumerate(lab) if label_sub in l][0]


# --------------------------------------------------------------------------
# UHF atoms / molecules -> single-spin alpha or beta AO 1-RDM
# --------------------------------------------------------------------------
def uhf_state(atom: str, basis: str, spin: int, charge: int = 0, spinch: str = "a"):
    mol = gto.M(atom=atom, basis=basis, spin=spin, charge=charge, verbose=0)
    mf = scf.UHF(mol)
    mf.max_cycle = 200
    mf.kernel()
    dm = mf.make_rdm1()
    P = dm[0] if spinch == "a" else dm[1]
    return mol, np.asarray(P), {"method": "UHF", "spin_channel": spinch,
                                "e_tot": float(mf.e_tot), "converged": bool(mf.converged)}


def casscf_natorb_state(atom: str, basis: str, spin: int, ncas: int, nelecas,
                        charge: int = 0):
    """CASSCF single-spin alpha AO 1-RDM (N-representable natural orbitals,
    per-spin occupations guaranteed in [0, 1])."""
    mol = gto.M(atom=atom, basis=basis, spin=spin, charge=charge, verbose=0)
    mf = scf.RHF(mol) if spin == 0 else scf.ROHF(mol)
    mf.max_cycle = 200
    mf.kernel()
    mc = mcscf.CASSCF(mf, ncas, nelecas)
    mc.max_cycle_macro = 60
    mc.kernel()
    dma, dmb = mc.make_rdm1s()
    return mol, np.asarray(dma), {"method": f"CASSCF({nelecas},{ncas})",
                                  "spin_channel": "a", "e_tot": float(mc.e_tot),
                                  "converged": bool(mc.converged)}


def mp2_natorb_state(atom: str, basis: str, charge: int = 0):
    """MP2 relaxed single-spin alpha AO 1-RDM.  MP2 densities are not strictly
    N-representable; occupation bounds are checked downstream and reported."""
    mol = gto.M(atom=atom, basis=basis, spin=0, charge=charge, verbose=0)
    mf = scf.RHF(mol)
    mf.kernel()
    pt = mp.MP2(mf)
    pt.kernel()
    dm_mo = pt.make_rdm1()                 # spatial, MO basis
    C = mf.mo_coeff
    dm_ao = C @ dm_mo @ C.T
    P = 0.5 * dm_ao                        # single spin channel
    return mol, np.asarray(P), {"method": "MP2-natorb", "spin_channel": "a",
                                "e_tot": float(mf.e_tot + pt.e_corr),
                                "converged": bool(mf.converged)}


# --------------------------------------------------------------------------
# genuinely complex (broken time-reversal) single-spin 1-RDMs
# --------------------------------------------------------------------------
def complex_atom_pplus(sym: str, basis: str, spin: int, extra_pz: bool):
    """Occupy core {1s,2s} (+ optional 2pz) plus the complex orbital
    p_+ = (2px + i 2py)/sqrt(2); leave p_- empty.  Rank >= 3 so the
    gauge-invariant 3-point ring invariant is non-zero."""
    mol = gto.M(atom=f"{sym} 0 0 0", basis=basis, spin=spin, verbose=0)
    mf = scf.UHF(mol)
    mf.kernel()
    Ca = mf.mo_coeff[0]
    S = mol.intor("int1e_ovlp")
    raw = np.zeros(mol.nao, complex)
    raw[_ao(sym, "2px", mol)] = 1.0
    raw[_ao(sym, "2py", mol)] = 1.0j
    vpp = raw / np.sqrt((raw.conj() @ S @ raw).real)
    cols = [Ca[:, 0].astype(complex), Ca[:, 1].astype(complex)]
    if extra_pz:
        pz = np.zeros(mol.nao, complex)
        pz[_ao(sym, "2pz", mol)] = 1.0
        cols.append(pz / np.sqrt((pz.conj() @ S @ pz).real))
    cols.append(vpp)
    C = _orthonorm(np.stack(cols, axis=1), S)
    P = C @ C.conj().T
    return mol, P, {"method": "complex-p_plus", "spin_channel": "a",
                    "e_tot": None, "converged": True}


def complex_h3_ring(R: float, basis: str):
    """Equilateral H3 ring, occupy the totally-symmetric real orbital a and the
    complex rotating orbital e_+ = (s1 + w s2 + w^2 s3)/sqrt(3) (w = exp(2pi i/3)).
    Rank-2 genuinely complex single-spin 1-RDM (uniform-field / Peierls phase)."""
    ang = np.array([0.0, 2 * np.pi / 3, 4 * np.pi / 3])
    atoms = "; ".join(f"H {R*np.cos(a):.10f} {R*np.sin(a):.10f} 0.0" for a in ang)
    mol = gto.M(atom=atoms, basis=basis, spin=2, charge=1, verbose=0)
    S = mol.intor("int1e_ovlp")
    Shi = core._mat_pow(S, -0.5)
    a = Shi @ (np.array([1.0, 1.0, 1.0]) / np.sqrt(3))
    ep = Shi @ (np.array([1.0, W, W ** 2]) / np.sqrt(3))
    C = _orthonorm(np.stack([a, ep], axis=1).astype(complex), S)
    P = C @ C.conj().T
    return mol, P, {"method": "complex-e_plus-ring", "spin_channel": "a",
                    "e_tot": None, "converged": True}
