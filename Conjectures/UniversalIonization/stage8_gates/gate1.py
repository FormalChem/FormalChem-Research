"""Run all Be finite-space calculations with at most four single-thread workers."""
from concurrent.futures import ProcessPoolExecutor
from orbitals import box, gaussian, np, write
from pqg import Relaxation
from fci_schur import solve_ci
from three_index import run as three_index
from fractions import Fraction
import pyscf
import cvxpy


def calculate(raw, shells=None):
    if shells is not None:
        offsets = np.cumsum([0] + [2*l+1 for l in raw.ls])
        ix = np.concatenate([np.arange(offsets[i], offsets[i+1]) for i in shells])
        b, u = raw.select(shells).rotate_core()
        emb = u.T@np.eye(len(raw.h))[ix]
        fci = solve_ci(b, raw, emb, project_trial=(len(b.h)==14))
    else:
        b = raw.rotate_core()[0]
        fci = solve_ci(b)
    rdm = Relaxation(b.ls)
    pqg = {str(n): rdm.solve(b, n) for n in (4, 5, 6)}
    core, anion, dianion = [fci[str(n)]['E_Ha'] for n in (4, 5, 6)]
    bounds = {k: Fraction(fci[k]['trial_upper_exact']) for k in '456'}
    lower = {k: Fraction(pqg[k]['dual_lower_exact']) for k in '456'}
    gap = bounds['4']-lower['4']
    lo = lower['6']
    data = dict(basis=b.meta, spatial=len(b.h), l_shells=b.ls, FCI=fci, PQG=pqg,
                expanded_residual_shells=raw.ls if shells is not None else None,
                FCI6_minus_FCI5_Ha=dianion-anion, FCI5_minus_FCI4_Ha=anion-core,
                dual6_minus_upper4_Ha=float(lo-bounds['4']), dual6_minus_upper5_Ha=float(lo-bounds['5']),
                dyadic_exact_differences=dict(dual6_minus_upper4=str(lo-bounds['4']),
                    dual6_minus_upper5=str(lo-bounds['5']), core_gap_upper=str(gap)),
                core_gap_estimate_Ha=core-pqg['4']['primal_Ha'],
                core_gap_upper_Ha=float(gap), core_below_0p02=gap<Fraction(1,50))
    if shells is not None and len(b.h)==14:
        # Use the same embedded trial for the extended-space comparison. No
        # need to assume exact invariance across binary64 orbital rotations.
        ext = Relaxation(raw.ls)
        lower_ext = {k:ext.solve(raw,int(k)) for k in "456"}
        le = {k: Fraction(v["dual_lower_exact"]) for k,v in lower_ext.items()}
        ue = {k: Fraction(fci[k]["expanded_trial"]["trial_upper_exact"]) for k in "456"}
        data["expanded"] = dict(spatial=len(raw.h), PQG=lower_ext,
            FCI="not_run in expanded space. Variational uppers from embedded 14-orbital FCI vectors.",
            dual6_minus_upper4_exact=str(le["6"]-ue["4"]),
            dual6_minus_upper5_exact=str(le["6"]-ue["5"]),
            dual6_minus_upper5_Ha=float(le["6"]-ue["5"]),
            trial_minus_lower_Ha={k:float(ue[k]-le[k]) for k in "456"})
    print(raw.meta.get('R_box_bohr',raw.meta.get('gaussian')), b.ls,
          'E4 E5 E6 core_gap_upper dual6-U5',core,anion,dianion,float(gap),float(lo-bounds["5"]),flush=True)
    return data


def series(radius):
    if not radius:
        b = gaussian('ccpvdz', extras=True)
        return {name: calculate(gaussian(name)) for name in ('sto3g','6-31g')} | {
            'ccpvdz_sp': calculate(b, [0,1,2,4,5]),
            'ccpvdz': calculate(b, [0,1,2,4,5,7])}
    b = box(radius, counts=(4,3,1))
    fine = box(radius, counts=(4,3,1), nq=20)
    delta = {attr: float(abs(getattr(b,attr)-getattr(fine,attr)).max()) for attr in ('h','v','r')}
    b.meta.update(gauss_14_vs_20_max_abs=delta)
    return {f'FEM_{radius}_sp': calculate(b, [0,1,2,4,5]),
            f'FEM_{radius}_spd': calculate(b, [0,1,2,4,5,7])}


def main():
    records = {}
    with ProcessPoolExecutor(4) as pool:
        for group in pool.map(series, [40,25,15,10,None]):
            records.update(group)
    box_diffs = {}
    for r in [10,15,25,40]:
        sp, spd = (records[f'FEM_{r}_{k}'] for k in ['sp','spd'])
        box_diffs[r] = {str(n): spd['FCI'][str(n)]['E_Ha']-sp['FCI'][str(n)]['E_Ha']
                        for n in range(4,7)}
    write('gate1_be2m_2rdm_dvr.json', dict(
        Z=4, N=[4,5,6], units="Hartree and Bohr", versions=dict(
            pyscf=pyscf.__version__, cvxpy=cvxpy.__version__, numpy=np.__version__),
        method=dict(hamiltonian="sum_i(-Delta_i/2-4/r_i)+sum_{i<j}1/r_ij",
                    FCI="PySCF determinant action, Davidson, minimal |Ms| includes every S. Numerical Ritz upper estimates, no eigenvalue index enclosure.",
                    P="P_ij,kl=<a_i^+ a_j^+ a_l a_k>, i<j,k<l. tr P=N(N-1)/2",
                    gamma="gamma_ik=sum_j P_ij,kj/(N-1)",
                    Q="I-wedge(gamma)+P", G="G_ij,kl=delta_jl gamma_ik-P_il,kj",
                    symmetry="SO(3) x parity x SU(2) average, real in complex spherical basis. No imposed spin or angular momentum.",
                    dual="For actual binary64 h,W in complex spherical representation: lift dual matrices over all magnetic/spin copies, quantize Gram factors, form exact integer residual R on wedge after gamma contraction. Lower bound = -tr Y_Q - binom(N,2)*(trace_multiplier + max_row_abs_sum(R)).",
                    upper="Project the FCI vector onto real or imaginary components and a magnetic/parity sector, quantize to integer determinant coefficients. Integer sum of pair-removal Gram contractions over the same h,W yields a rational trial upper.",
                    precision="Exact rational dual and variational upper for dyadic projected Hamiltonian only. No enclosure of analytic integral rounding, basis truncation or continuum. FCI eigenvalues and primal are numerical estimates.",
                    schur="P=RHF 1s^2 2s^2 filled, B=QHP. F(E)=PHP-B*(QHQ-E)^(-1)B. z=P psi6/||P psi6||. Trial shift is one direction only. Worst norm estimate uses numerical Q bottom.",
                    FEM="Lobatto finite elements, DVR HF orbital selection, compact projected u_p=r^2 exp(-1.15r) plus lowest p virtual orthogonalized. Full angular multiplets. Galerkin integrals re-evaluated separately.",
                    tail="Expanded residual ||(H_expanded-E)psi|| after orbital embedding; FEM adds 4th s and 3rd p, cc-pVDZ adds s,p exponent .006. Smaller sp rows also omit d. Fixed-box and finite-enlargement diagnostics only.",
                    HVZ="E6<=E5<=E4 for continuum infima. Finite positive differences cannot certify equality or absence of threshold eigenstates. Net residual ion -1 gives repulsion +1/r for electron six."),
        preliminary_probe=dict(status="failed", model="40 Bohr 4s2p1d DVR virtual orbitals without compact p",
            failure="Unshifted Davidson preconditioner selected E4=-14.337259 above RHF and failed N=5 residual 0.266 Ha.",
            change="Positive preconditioner, lowest diagonal plus random seed and compact p. Final bounds use integer trials independent of Davidson root ordering."),
        results=records, FEM_FCI_spd_minus_sp_Ha=box_diffs,
        core_gap_upper_max_Ha=max(v['core_gap_upper_Ha'] for v in records.values()),
        T1_T2=dict(trigger="core gap >0.02 Ha", triggered=any(
            v['core_gap_upper_Ha']>.02 for v in records.values()),
            status="optional small-space comparison", sto3g=three_index()),
        continuum_sign="unknown: equality vs strict binding",
        uniform_core_supremum="unknown", nonbinding_certified=False))


if __name__ == '__main__':
    main()
