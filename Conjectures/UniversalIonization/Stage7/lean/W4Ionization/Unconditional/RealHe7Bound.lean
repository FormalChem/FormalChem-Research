import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHe7Exclusion
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHe4Main

namespace W4Ionization.Unconditional
open RealHamiltonian

theorem real_he_ionization_bound_le_two (N : ℕ) (hN : 3 ≤ N) :
    E 2 N = E 2 (N - 1) ∧ ¬ HasEigenLeThreshold 2 N := by
  rcases hN.eq_or_lt with rfl | h
  · exact ⟨energy_eq_threshold_of_not_hasEigen (by decide) (by decide)
      real_he3_not_hasEigenLeThreshold, real_he3_not_hasEigenLeThreshold⟩
  exact real_he_ionization_bound_le_three N h

end W4Ionization.Unconditional
