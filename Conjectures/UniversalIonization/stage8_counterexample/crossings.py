"""Charge-continuation diagnostics in fixed finite spaces. No Zc certification here."""
from atomic_ci import TemporaryDirectory, cisd, lib, mean_field, molecule, np, radial, save
from pyscf import ao2mo, fci, mcscf, symm
from pyscf.scf.atom_hf import AtomSphAverageRHF
from scipy.optimize import brentq

# Frozen 1s, target a component of 2S, 1S, 2P, 3P respectively.
SECTORS = {2: ((0, 0), 0), 3: ((1, 0), 0), 4: ((1, 1), 0),
           5: ((2, 1), 7), 6: ((3, 1), 1)}


def active_orbitals(mf, n, fine):
    m = mf.mol
    if n < 6:
        return mf.mo_coeff
    # Average B- UCISD 1-RDM over each magnetic multiplet and diagonalize
    # outside the neutral 1s. Freeze this same subspace for both charges.
    m6 = m.copy()
    m6.charge = -1
    m6.spin = 2
    _, dm = cisd(mean_field(m6, 5))
    sc = mf.get_ovlp() @ mf.mo_coeff
    dm_mo = sc.T @ dm.sum(axis=0) @ sc
    c = [mf.mo_coeff[:, :1]]
    offset = 0
    for l, keep in enumerate((5, 4, 2) if fine else (4, 4, 1)):
        d = 2*l+1
        shells = sum(m.bas_nctr(i) for i in range(m.nbas) if m.bas_angular(i)==l)
        start = offset + int(l == 0)
        offset += d*shells
        nb = (offset-start)//d
        block = dm_mo[start:offset, start:offset].reshape(nb, d, nb, d)
        _, u = np.linalg.eigh(np.einsum('aibi->ab', block))
        c.append(mf.mo_coeff[:, start:offset] @ np.kron(u[:, ::-1][:, :keep], np.eye(d)))
    return np.hstack(c)


def scan(n, fine):
    ref = n-1
    family = "aug-cc-pvtz" if fine else "aug-cc-pvdz"
    extras = [(0, .003), (0, .00004), (1, .002)]
    if n in (3, 5):
        extras.extend([(0, 4.e-7), (1, 2.e-5), (1, 2.e-7)] if fine else [(1, 2.e-5)])
    m = molecule(ref, ref, ref % 2, family, extras)
    mf = AtomSphAverageRHF(m)
    mf.chkfile = None
    mf.kernel()
    c = active_orbitals(mf, n, fine)
    dim = c.shape[1]-1
    h, e0 = mcscf.casci.h1e_for_cas(mf, c, dim, 1)
    rinv = c.T @ m.intor_symmetric("int1e_rinv") @ c
    r = c.T @ radial(m) @ c
    eri = ao2mo.kernel(m, c[:, 1:])
    labels = symm.label_orb_symm(m, *symm.symm_adapted_basis(m, 'D2h')[::-1], c[:, 1:])
    seeds = {}

    def solve(z, k):
        electrons, irrep = SECTORS[k]
        h1 = h+(ref-z)*rinv[1:, 1:]
        core = e0+2*(ref-z)*rinv[0, 0]
        if k == 2:
            return dict(E_var_Ha=float(core), sum_r_bohr=float(2*r[0,0]), converged=True)
        if k == 3:
            ix = labels == irrep
            energy, vecs = np.linalg.eigh(h1[ix][:, ix])
            u = vecs[:, 0]
            return dict(E_var_Ha=float(core+energy[0]),
                        sum_r_bohr=float(2*r[0,0]+u@r[1:,1:][ix][:,ix]@u), converged=True)
        solver = fci.direct_spin1_symm.FCISolver(m)
        solver.spin = electrons[0]-electrons[1]
        solver.verbose = 0
        solver.max_space = 24
        solver.max_cycle = 120
        solver.conv_tol = 2.e-11
        solver.conv_tol_residual = 1.e-6
        energy, vec = solver.kernel(h1, eri, dim, electrons, orbsym=labels, wfnsym=irrep,
                                    ci0=seeds.get(k), ecore=core)
        seeds[k] = vec
        rd = solver.make_rdm1(vec, dim, electrons)
        return dict(E_var_Ha=float(energy), sum_r_bohr=float(2*r[0,0]+np.sum(rd*r[1:,1:])),
                    converged=bool(solver.converged))

    cache = {}
    def gap(z):
        z = float(z)
        if z not in cache:
            p, q = solve(z, n-1), solve(z, n)
            value = q['E_var_Ha']-p['E_var_Ha']
            cache[z] = dict(Z=z, parent=p, target=q, gap_Ha=value,
                            difference_sum_r_bohr=q['sum_r_bohr']-p['sum_r_bohr'])
            print(n, family, z, value, p["converged"], q["converged"], flush=True)
        return cache[z]['gap_Ha']
    gap(ref)
    gap(ref-.001)
    if n == 6:
        gap(4.0)
    lo, hi = ref-.2, ref+.15
    crossing = None
    if gap(lo) > 0 > gap(hi):
        root = brentq(gap, lo, hi, xtol=1.e-6)
        left, right = root-.000005, root+.000005
        if gap(left) > 0 > gap(right):
            crossing = [left, right]
    return dict(N=n, basis=family, extras_l_alpha=extras, active_dim=dim, reference=ref,
                parent_and_target_sectors=[SECTORS[n-1], SECTORS[n]],
                sign_change_window=crossing, rows=[cache[z] for z in sorted(cache)])


if __name__ == '__main__':
    with TemporaryDirectory() as tmp:
        lib.param.TMPDIR = tmp
        out = [scan(n, fine) for n in range(3,7) for fine in (False, True)]
        save("finite_crossings.json", out)
