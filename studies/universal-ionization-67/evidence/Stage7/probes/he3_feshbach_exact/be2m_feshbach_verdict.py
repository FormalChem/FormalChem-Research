"""Secondary target: can Feshbach-Schur close the remaining ~0.079 Ha Schur term for Be2- ?

Question (from the parent task): is a clean Cauchy-Schwarz / operator-norm bound on
    T = <psi_P | H Q (Q H Q - z)^{-1} Q H | psi_P>
mathematically viable in the continuum Dirichlet ball B(0,25), given the certified core
gap  Q H Q - z >= 0.889 Ha, with PHQ built from the Coulomb 1/|x_i-x_j| coupling?

Structural facts (read from the existing Be probe JSONs):
  * The box is ALREADY solved rigorously by the project's PQG dual: certified lower bound
    E >= -14.4806 Ha at R=25,N=6, above the neutral-Be threshold z=-14.667356 (margin +0.187).
    So Feshbach-Schur is an ALTERNATIVE route, not a necessity.
  * The clean Cauchy-Schwarz bound collapses the resolvent to its smallest denominator:
        T <= ||Q H psi_P||^2 / gap,     gap = inf spec(QHQ) - z.
    ||Q H psi_P||^2 = <psi_P|H Q H|psi_P> is the energy VARIANCE of H in the core-projected
    trial.  It is finite (H psi_P in L^2 for a smooth confined core) but dominated by the
    UNCANCELLED electron-electron Coulomb cusp in H psi_P, whose L^2 weight sits at high
    energy.  Dividing that whole variance by the small gap massively over-weights the
    high-energy tail, so the bound overshoots the available margin.

This script makes the mechanism concrete and COMPUTABLE in neutral He (same Coulomb physics,
numpy-only), comparing in the full CI space:
    T_true(z) = <d|HQ(QHQ-z)^{-1}QH|d>     (full resolvent, exact in-basis)
    T_CS(z)   = ||QH|d>||^2 / (lambda_min(QHQ) - z)   (gap-collapsed Cauchy-Schwarz)
for d = the dominant (Hartree-like) single determinant.  The ratio T_CS/T_true quantifies
the looseness.  The same mechanism, with MORE electron pairs and the SAME small ~0.9 Ha gap,
applies a fortiori to Be2-.
"""
import json
from pathlib import Path
import numpy as np
import hecore as hc

ROOT = Path(__file__).resolve().parent
BE = ROOT.parent / "newtool_feshbach_be2m"


def he_demo():
    R = 20
    h, eri, eric, ell, aux = hc.basis(R, order=240)
    mat, dets = hc.ci_matrix(h, eri, 2)
    w = np.linalg.eigvalsh(mat)
    E_fci = float(w[0])
    # Dominant determinant = lowest diagonal entry of the CI matrix (Hartree-like |phi0^2>).
    d = int(np.argmin(np.diag(mat)))
    E_P = float(mat[d, d])
    D = mat.shape[0]
    Qidx = [i for i in range(D) if i != d]
    QHQ = mat[np.ix_(Qidx, Qidx)]
    QHd = mat[Qidx, d]                           # coupling vector QH|d>
    norm2 = float(QHd @ QHd)                     # ||QH|d>||^2 = Var_d(H)
    lam_min = float(np.linalg.eigvalsh(QHQ)[0])

    rows = []
    for z in [E_P - 0.1, E_P - 0.5, E_fci - 0.05]:
        x = np.linalg.solve(QHQ - z * np.eye(len(Qidx)), QHd)
        T_true = float(QHd @ x)
        gap = lam_min - z
        T_cs = norm2 / gap
        rows.append(dict(z=z, gap_QHQ_minus_z=gap, T_true=T_true, T_cauchy_schwarz=T_cs,
                         overweight_ratio=T_cs / T_true))
    return dict(E_fci=E_fci, E_dominant_det=E_P, variance_QHd_norm2=norm2,
                lambda_min_QHQ=lam_min, correlation_E_fci_minus_det=E_fci - E_P,
                probes=rows,
                note=("T_CS overshoots T_true by the shown ratio even in this cusp-truncated "
                      "s+p basis; the true continuum variance is larger still, so the "
                      "gap-collapsed Cauchy-Schwarz bound is far looser than the margin."))


def be_context():
    schur = json.loads((BE / "schur.json").read_text())
    gap = json.loads((BE / "core_gap.json").read_text())
    cert = json.loads((BE / "certified_spectra.json").read_text())
    z = -14.667356
    row25 = next(b for b in schur["box"] if b["R"] == 25 and b["N"] == 6)
    gap25 = next(g for g in gap if g["R"] == 25 and g["N"] == 6)
    cert25 = next(c for c in cert if c["R"] == 25 and c["N"] == 6)
    return dict(
        threshold_neutral_Be=z,
        certified_box_lower_bound=cert25["PQG_lower_float"],
        certified_margin_above_threshold=cert25["PQG_lower_float"] - z,
        schur_subtraction_true=row25["schur_subtraction_at_reference_along_ground_P"],
        certified_core_gap=gap25["threshold_gap_float"],
        remark=("Box already rigorous via PQG (margin +0.187 Ha). For a Feshbach route the "
                "Schur term must be bounded above; a single gap-collapsed Cauchy-Schwarz step "
                "is finite but far too loose (see he_demo overweight ratios)."))


def main():
    out = dict(
        secondary_target="Be2- Feshbach-Schur closeability",
        he_mechanism_demo=he_demo(),
        be_context=be_context(),
        verdict=(
            "NO for a single clean Cauchy-Schwarz/operator-norm Feshbach-Schur step. The Schur "
            "term is finite (H psi_P in L^2) but equals the full energy variance divided by the "
            "~0.9 Ha certified gap; the uncancelled e-e Coulomb cusp puts most of that variance "
            "at high energy, so collapsing the resolvent to the gap overshoots the margin. This "
            "is a looseness barrier, not a fundamental one. Viable closures: (a) the PQG certified "
            "lower bound already in hand (margin +0.187 Ha); (b) a cusp-corrected/Jastrow core "
            "projector P so H psi_P loses the e-e singularity and Var/gap < margin; (c) a Temple / "
            "spectrally-weighted second-order bound that keeps the resolvent weighting."),
    )
    (ROOT / "be2m_feshbach_verdict.json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
