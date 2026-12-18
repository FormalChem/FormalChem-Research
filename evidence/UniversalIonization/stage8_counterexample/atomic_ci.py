"""Single-centre, spin-orbital Rayleigh quotients in Hartree atomic units."""
import os

for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
            "NUMEXPR_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[key] = "1"
os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["PYTHONDONTWRITEBYTECODE"] = "1"

import json
from fractions import Fraction as Q
from math import gamma
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
import pyscf
from pyscf import ci, gto, lib, scf

HERE = Path(__file__).resolve().parent
ALPHAS = (0.001, 0.00001, 0.0000001)
lib.num_threads(1)


def save(name, data):
    (HERE / name).write_text(json.dumps(data, indent=2, allow_nan=False) + "\n")


def radial(mol, power=1):
    # All shells (including ghost shells) are concentric. Solid harmonics
    # are orthogonal in (l,m). The radial integral includes r^2 dr.
    out = np.zeros((mol.nao, mol.nao))
    loc = mol.ao_loc_nr()
    for i in range(mol.nbas):
        l = mol.bas_angular(i)
        ix = slice(loc[i], loc[i+1])
        p = l + (3 + power) / 2
        for j in range(i+1):
            if l != mol.bas_angular(j):
                continue
            jx = slice(loc[j], loc[j+1])
            a = np.add.outer(mol.bas_exp(i), mol.bas_exp(j))
            v = mol._libcint_ctr_coeff(i).T @ (0.5 * gamma(p) / a**p) @ mol._libcint_ctr_coeff(j)
            out[ix, jx] = np.kron(v, np.eye(2*l+1))
            out[jx, ix] = out[ix, jx].T
    return out


def molecule(ref, electrons, spin, family, extras):
    symbol = gto.mole._std_symbol(ref)
    basis = gto.basis.load(family, symbol) + [[l, [x, 1.]] for l, x in extras]
    return gto.M(atom=[(symbol, (0, 0, 0))], unit="Bohr", basis={symbol: basis},
                 spin=spin, charge=ref-electrons, verbose=0, max_memory=2600)


def mean_field(m, z):
    mf = scf.UHF(m)
    mf.chkfile = None
    mf.conv_tol = 1e-10
    mf.max_cycle = 70
    h = m.intor_symmetric("int1e_kin") - z * m.intor_symmetric("int1e_rinv")
    mf.get_hcore = lambda mol=None: h
    mf.kernel()
    return mf


def cisd(mf, frozen=0, cycles=60, contract_density=False):
    # Independently evaluate the Rayleigh quotient of the returned vector,
    # including for an incompletely converged Davidson diagonalization.
    solver = ci.UCISD(mf, frozen=frozen)
    solver.max_cycle = cycles
    solver.conv_tol = 1e-10
    eris = solver.ao2mo(mf.mo_coeff)
    _, vec = solver.kernel(eris=eris)
    vec /= np.linalg.norm(vec)
    hv = solver.contract(vec, eris)
    corr = float(vec @ hv)
    residual = float(np.linalg.norm(hv - corr*vec))
    dm = np.asarray(solver.make_rdm1(vec, ao_repr=True))
    m = mf.mol
    overlap = m.intor_symmetric("int1e_ovlp")
    # In the AO metric, the largest radial first moment on a natural
    # orbital is unstable at tiny occupation. Use the invariant total.
    energy_hf = float(mf.energy_tot(dm=mf.make_rdm1()))
    record = dict(two_Ms=int(m.spin), spatial_orbitals=m.nao,
                  converged_UHF=bool(mf.converged), converged_CI=bool(solver.converged),
                  UHF_Ha=energy_hf, E_var_Ha=energy_hf + corr,
                  sum_r_bohr=float((dm.sum(axis=0)*radial(m)).sum()),
                  projected_residual_Ha=residual, dimension=len(vec),
                  density_trace=float((dm.sum(axis=0)*overlap).sum()))
    if contract_density:
        aa, ab, bb = solver.make_rdm2(vec, ao_repr=True)
        eri = m.intor("int2e")
        w = sum(f*np.einsum("pqrs,pqrs", eri, d) for f, d in
                ((.5,aa), (1.,ab), (.5,bb)))
        record["E_from_densities_Ha"] = float(w+np.sum(dm.sum(axis=0)*mf.get_hcore()))
    return record, dm


def spectator(m, dm, z, alpha):
    # Antisymmetrize a spin orbital orthogonal to the entire parent CI space.
    # Slater-Condon gives the exact trial increment h+J-K from its 1-RDM.
    ghost = gto.M(atom="ghost-H 0 0 0", basis={"ghost-H": [[0, [alpha, 1.]]]}, verbose=0)
    ext = m + ghost
    s = ext.intor_symmetric("int1e_ovlp")
    v = np.r_[-np.linalg.solve(s[:-1, :-1], s[:-1, -1]), 1.]
    v /= np.sqrt(v @ s @ v)
    h = ext.intor_symmetric("int1e_kin") - z * ext.intor_symmetric("int1e_rinv")
    j, k = scf.hf.get_jk(ext, np.outer(v, v))
    inc = v @ h @ v + np.sum(dm.sum(axis=0)*j[:-1, :-1])
    exchange = np.einsum("sij,ij->s", dm, k[:-1, :-1])
    return dict(alpha=alpha, added_r_bohr=float(v @ radial(ext) @ v),
                trial_increment_Ha=float(inc-max(exchange)),
                exchange_spin=["alpha", "beta"][int(exchange.argmax())],
                free_gaussian_increment_Ha=1.5*alpha+np.sqrt(8*alpha/np.pi),
                max_overlap=float(np.abs((s @ v)[:-1]).max()))


def hydrogenic_floor(z, n):
    # Pauli filling of bare -Z/r energy levels after dropping pair repulsion.
    total = Q(0)
    shell = 1
    while n:
        number = min(n, 2*shell**2)
        total -= Q(number*z*z, 2*shell**2)
        n -= number
        shell += 1
    return total


def threshold_floor(z):
    if z == 2:
        return Q(-1451869, 500000), "real_he_temple_lower + real_he_exact_Nc_eq_two"
    return hydrogenic_floor(z, z+1), "hydrogenic_Pauli"


def spin_options(z):
    # Low valence Hund sectors, plus a channel obtained by attaching spin 1/2.
    hund = [0, 1, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0, 1, 2, 3, 2, 1, 0, 1, 0]
    first = {hund[z+1], abs(hund[z]-1)}
    second = {hund[z+2]} | {abs(s-1) for s in first} | {s+1 for s in first}
    return sorted(first), sorted(second)


def species(z):
    family = "aug-cc-pvqz" if z <= 2 else "aug-cc-pvtz"
    # Freeze the Ne core in 3rd period CI only. All orbitals remain occupied
    # in both the determinant and the CI Hamiltonian. No pseudopotential.
    frozen = 0 if z <= 10 else 5
    rows = []
    for step in range(len(ALPHAS)+1):
        extra = [] if step == 0 else [(1, .0025)] + [(0, a) for a in ALPHAS[:step]]
        pair = []
        for charge, spins in enumerate(spin_options(z), start=1):
            trials = []
            for spin in spins:
                m = molecule(z, z+charge, spin, family, extra)
                rec, dm = cisd(mean_field(m, z), frozen)
                if charge == 1 and step == 0:
                    rec["projected_s_attachment"] = [spectator(m, dm, z, a) for a in ALPHAS]
                trials.append(rec)
            pair.append(sorted(trials, key=lambda x: x["E_var_Ha"]))
        one, two = (p[0] for p in pair)
        rows.append(dict(added_l_alpha=extra, monoanion=pair[0], dianion=pair[1],
                         gap_Ha=two["E_var_Ha"] - one["E_var_Ha"],
                         difference_sum_r_bohr=two["sum_r_bohr"] - one["sum_r_bohr"]))
        print("Z", z, "step", step, "gap", rows[-1]["gap_Ha"], flush=True)
    lower, source = threshold_floor(z)
    u1 = min(r["monoanion"][0]["E_var_Ha"] for r in rows)
    u2 = min(r["dianion"][0]["E_var_Ha"] for r in rows)
    product = min(p["E_var_Ha"] + a["trial_increment_Ha"]
                  for p in rows[0]["monoanion"] for a in p["projected_s_attachment"])
    return dict(Z=z, symbol=gto.mole._std_symbol(z), basis=family, frozen_core=frozen,
                E_var_mono_Ha=u1, E_var_di_Ha=min(u2, product),
                best_trial_gap_Ha=min(u2, product)-u1, scan=rows,
                E_lower_mono_Ha=str(lower), lower_bound_source=source,
                U_di_minus_L_mono_Ha=min(u2, product)-float(lower))


def compute(z):
    with TemporaryDirectory() as tmp:
        lib.param.TMPDIR = tmp
        return species(z)


if __name__ == "__main__":
    from concurrent.futures import ProcessPoolExecutor
    with ProcessPoolExecutor(max_workers=5) as pool:
        results = list(pool.map(compute, range(1, 19)))
    save("light_ci.json", results)
