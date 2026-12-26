module

public import FormalChemResearch.UniversalIonization.Spectral.RealSublinearCases

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional

open AtomicIonization.RealHamiltonian

theorem real_asymptotic_neutrality_sublinear (Z N : ℕ) (hZ : 1 ≤ Z)
    (hN : (Z : ℝ) + 180 * (Z : ℝ) ^ ((8 : ℝ) / 9) < N) :
    E Z N = E Z (N - 1) ∧ ¬ HasEigenLeThreshold Z N :=
  Screening.fromAnalytic Screening.analytic Z hZ N hN

end AtomicIonization.Unconditional
