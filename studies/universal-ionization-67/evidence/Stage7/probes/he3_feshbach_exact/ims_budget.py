"""IMS geometric-localization budget for He-minus (N=3, Z=2).

Partition R^9 by k = number of electrons inside B(0,R1), with a smooth cutoff of width
L = R2 - R1.  IMS: H_{3,2} >= sum_k J_k (H_{3,2} - eps) J_k with localization error
    eps(L) = 3 * pi^2 / (8 L^2)        (3 particles, optimal-cosine cutoff, conservative).
We need every sector energy >= E(2,2) = -2.903724 (the He+e- threshold) up to eps.

Sector lower bounds assembled from this session's certified/numerical pieces and
elementary HVZ sub-system bounds:
  k=0  all 3 outside r>R1:  each electron >= -Z/R1 (kinetic>=0, repulsion>=0)
                            => E_0 >= -3*Z/R1 = -6/R1.
  k=1  He+ core (>= -2.0) + 2 outer electrons in the net +1 field (>= 2 * -0.5):
                            => E_1 >= -2.0 - 1.0 = -3.0  (crude; true ~ -2.5).
  k=2  Feshbach onto Phi_He: inner = E(2,2); outer s-electron operator
                            -1/2 Delta - alpha/(2 r^4) >= 0 for R1 >= 2*sqrt(alpha)=2.352
                            (Hardy; numerics: already >0 for R1 >= 0.37).  Direct monopole
                            term decays exponentially (Newton).  => E_2 >= E(2,2).
  k=3  all 3 in B(0,R2):    E_box(3,2), computed (variational UPPER bound) in
                            he_ball_energies.json; difference to E_box(2,2) extrapolates to
                            0^+ as R2->inf => E_3 -> E(2,2)^+ (non-binding).
Pure CPU, numpy only.
"""
import json
from math import pi, sqrt
from pathlib import Path
import numpy as np

ROOT = Path(__file__).resolve().parent
E22 = -2.903724377          # exact neutral-He ground energy (literature threshold)
Z = 2.0
ALPHA = 1.383192


def main():
    ball = json.loads((ROOT / "he_ball_energies.json").read_text())
    ebox = {r["R"]: r for r in ball["ball"]}

    rows = []
    for R1 in [2.4, 3.0, 3.5]:
        for R2 in [8, 10, 12, 15, 20]:
            L = R2 - R1
            eps = 3 * pi**2 / (8 * L**2)
            E0 = -3 * Z / R1
            # k=1: inside e- + nucleus ~ He+ (-2.0); two outer e- see net +1 (Newton) => H- (-0.5277).
            E_Hminus = -0.527751
            E1 = -2.0 + E_Hminus                 # HVZ sub-system floor ~ -2.528
            E2 = E22                              # marginal (Feshbach + Hardy), needs R1>=2.352
            # k=3 upper bound from the box CI (variational); use the nearest computed R2.
            E3_ub = ebox[R2]["E_box_3_2_doublet"] if R2 in ebox else None
            hardy_ok = R1 >= 2.0 * sqrt(ALPHA)
            sector_min = min(E0, E1, E2)          # k=0,1,2 rigorous-style floors
            overall_lb = sector_min - eps
            rows.append(dict(R1=R1, R2=R2, L=L, ims_eps=eps,
                             E0_k0=E0, E1_k1=E1, E2_k2=E2, E3_k3_box_upperbound=E3_ub,
                             hardy_positivity_ok=bool(hardy_ok),
                             min_k012=sector_min, overall_lower_bound=overall_lb,
                             sectors_at_or_above_threshold=bool(sector_min >= E22 - 1e-9),
                             gap_to_threshold=overall_lb - E22))

    # Limit statement: with R1 fixed >= 2.352 and R2 -> inf (L -> inf), eps -> 0 and every
    # sector floor -> >= E(2,2); the binding sector k=2 equals E(2,2) exactly.
    limit = dict(
        R1_min_for_k0=6.0 / Z / abs(E22),        # R1 >= 6/(Z*|E22|) ~ 2.066 so E0 >= E22
        R1_min_for_hardy=2.0 * sqrt(ALPHA),
        conclusion=("For R1 >= 2.352 (Hardy) and R2 -> inf: eps -> 0, E0 -> 0 > E22, "
                    "E1 >= -2.528 (> E22), E2 = E22 (marginal), "
                    "E3 -> E22^+ . min over k=0,1,2 equals E22 (sector k=2), so "
                    "inf spec H_{3,2} >= E22 - eps -> E22, matching the "
                    "trivial upper bound inf spec <= E22. => no eigenvalue below threshold, "
                    "N_c(2)=2, provided each sector floor is upgraded to a CERTIFIED lower "
                    "bound (k=2 Feshbach with certified alpha+remainder; k=3 PQG dual; "
                    "k=0,1 rigorous HVZ)."))

    out = dict(threshold_E_2_2=E22, polarizability=ALPHA,
               ims_error_formula="3*pi^2/(8*L^2), L=R2-R1",
               budget=rows, limit_argument=limit,
               rigor_status=dict(
                   k0="elementary, rigorous",
                   k1="HVZ sub-system floor E(He+)+E(H-) = -2.528 (Newton screening); "
                      "above threshold by +0.376, but the Newton screening across the "
                      "cutoff shell needs a clean rigorous statement",
                   k2="rigorous outer positivity (Hardy, this session) + exp. monopole decay; "
                      "still needs certified alpha upper bound and multipole-remainder control",
                   k3="variational UPPER bound here; needs certified PQG LOWER bound (as in "
                      "the Be probe) to be a proof",
                   ims_constant="standard; constant 3*pi^2/8 should be verified for the "
                                "chosen partition"))
    (ROOT / "ims_budget.json").write_text(json.dumps(out, indent=2) + "\n")
    print(f"threshold E(2,2) = {E22}")
    print(" R1   R2   L    eps      E0       E1     E2       E3(UB)    min012   overall_LB  >thr")
    for r in rows:
        e3 = r["E3_k3_box_upperbound"]
        print(f"{r['R1']:4.1f} {r['R2']:4d} {r['L']:4.1f} {r['ims_eps']:.4f}  "
              f"{r['E0_k0']:7.3f}  {r['E1_k1']:5.2f}  {r['E2_k2']:7.4f}  "
              f"{e3:8.4f}  {r['min_k012']:7.4f}  {r['overall_lower_bound']:8.4f}   "
              f"{r['sectors_at_or_above_threshold']}")
    print("\n" + limit["conclusion"])


if __name__ == "__main__":
    main()
