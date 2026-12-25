module

public import FormalChemResearch.UniversalIonization.Spectral.RealLi5WeightedRemoval
public import FormalChemResearch.UniversalIonization.Spectral.RealLiGe6Main

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional

theorem real_li_ionization_bound_le_four :
    ∀ N : ℕ, 5 ≤ N →
      AtomicIonization.RealHamiltonian.E 3 N = AtomicIonization.RealHamiltonian.E 3 (N - 1) ∧
      ¬ AtomicIonization.RealHamiltonian.HasEigenLeThreshold 3 N := by
  intro N hN
  rcases eq_or_lt_of_le hN with rfl | h
  · exact ⟨energy_eq_threshold_of_not_hasEigen (by decide) (by decide) real_li5_not_hasEigen,
      real_li5_not_hasEigen⟩
  exact real_li_ionization_bound_le_five N h

end AtomicIonization.Unconditional
