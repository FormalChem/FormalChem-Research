import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealSublinearCases

namespace W4Ionization.Unconditional

open W4Ionization.RealHamiltonian

theorem real_asymptotic_neutrality_sublinear (Z N : ℕ) (hZ : 1 ≤ Z)
    (hN : (Z : ℝ) + 180 * (Z : ℝ) ^ ((8 : ℝ) / 9) < N) :
    E Z N = E Z (N - 1) ∧ ¬ HasEigenLeThreshold Z N :=
  Screening.fromAnalytic Screening.analytic Z hZ N hN

end W4Ionization.Unconditional
