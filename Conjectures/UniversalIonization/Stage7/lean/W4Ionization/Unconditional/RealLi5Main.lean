import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealLi5WeightedRemoval
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealLiGe6Main

namespace W4Ionization.Unconditional

theorem real_li_ionization_bound_le_four :
    ∀ N : ℕ, 5 ≤ N →
      W4Ionization.RealHamiltonian.E 3 N = W4Ionization.RealHamiltonian.E 3 (N - 1) ∧
      ¬ W4Ionization.RealHamiltonian.HasEigenLeThreshold 3 N := by
  intro N hN
  rcases eq_or_lt_of_le hN with rfl | h
  · exact ⟨energy_eq_threshold_of_not_hasEigen (by decide) (by decide) real_li5_not_hasEigen,
      real_li5_not_hasEigen⟩
  exact real_li_ionization_bound_le_five N h

end W4Ionization.Unconditional
