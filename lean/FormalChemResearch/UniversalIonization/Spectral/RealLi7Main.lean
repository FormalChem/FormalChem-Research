module

public import FormalChemResearch.UniversalIonization.Spectral.RealLi7Lower
public import FormalChemResearch.UniversalIonization.Spectral.RealLiAnionTrial
public import FormalChemResearch.UniversalIonization.Spectral.RealLi5Main

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open RealHamiltonian

theorem real_li_exact_Nc_eq_four :
    E 3 4 < E 3 3 ∧ ∀ N : ℕ, 5 ≤ N → E 3 N = E 3 (N - 1) ∧ ¬ HasEigenLeThreshold 3 N :=
  ⟨real_li_anion_upper.trans_lt (lt_of_lt_of_le (by norm_num) real_li_three_lower),
    real_li_ionization_bound_le_four⟩

end AtomicIonization.Unconditional
