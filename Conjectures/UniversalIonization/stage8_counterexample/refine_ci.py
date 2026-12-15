"""Additional ROHF-based CI references for incomplete UHF / Davidson runs."""
from concurrent.futures import ProcessPoolExecutor
import json
from atomic_ci import (HERE, TemporaryDirectory, lib, np, scf, cisd, molecule, save,
                       spectator, ALPHAS)


def refine(job):
    z, basis, extra, charge, spin, frozen = job
    with TemporaryDirectory() as tmp:
        lib.param.TMPDIR = tmp
        m = molecule(z,z+charge,spin,basis,extra)
        mf = scf.ROHF(m)
        mf.chkfile = None
        mf.max_cycle = 100
        mf.conv_tol = 1.e-10
        mf.level_shift = .05
        mf.kernel()
        if not mf.converged:
            mf = mf.newton()
            mf.max_cycle = 32
            mf.kernel()
        uhf = scf.addons.convert_to_uhf(mf)
        # ROHF orbital energies need not put all singly occupied orbitals
        # before virtuals. UCISD slices out the leading nocc columns per spin.
        before = [np.flatnonzero(row).tolist() for row in uhf.mo_occ]
        order = np.argsort(-uhf.mo_occ, axis=1, kind="stable")
        uhf.mo_coeff = np.array([mo[:, idx] for mo, idx in zip(uhf.mo_coeff, order)])
        uhf.mo_occ = np.take_along_axis(uhf.mo_occ, order, axis=1)
        uhf.mo_energy = np.take_along_axis(uhf.mo_energy, order, axis=1)
        rec, dm = cisd(uhf, frozen, cycles=140, contract_density=True)
        rec["input_occupied_indices"] = before
        rec["reference"] = "ROHF"
        rec["converged_ROHF"] = bool(mf.converged)
        rec.pop("converged_UHF")
        if charge == 1 and not extra:
            rec["projected_s_attachment"] = [spectator(m,dm,z,a) for a in ALPHAS]
        print(z,charge,spin,rec["converged_ROHF"],rec["converged_CI"],rec["E_var_Ha"],flush=True)
        return rec


if __name__ == "__main__":
    rows = json.loads((HERE/"light_ci.json").read_text())
    jobs = []
    for row in rows:
        for step in row["scan"]:
            for charge, key in enumerate(("monoanion","dianion"),1):
                for rec in step[key]:
                    if not (rec["converged_UHF"] and rec["converged_CI"]):
                        jobs.append((row["Z"],row["basis"],step["added_l_alpha"],charge,
                                     rec["two_Ms"],row["frozen_core"]))
    with ProcessPoolExecutor(max_workers=4) as pool:
        save("refined_ci.json", [dict(Z=job[0], added_l_alpha=job[2],charge=job[3], trial=rec)
                                 for job, rec in zip(jobs, pool.map(refine, jobs))])
