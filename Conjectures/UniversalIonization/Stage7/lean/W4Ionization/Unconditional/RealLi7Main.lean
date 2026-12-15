import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealLi7Lower
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealLiAnionTrial
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealLi5Main

namespace W4Ionization.Unconditional
open RealHamiltonian

theorem real_li_exact_Nc_eq_four :
    E 3 4 < E 3 3 ∧ ∀ N : ℕ, 5 ≤ N → E 3 N = E 3 (N - 1) ∧ ¬ HasEigenLeThreshold 3 N :=
  ⟨real_li_anion_upper.trans_lt (lt_of_lt_of_le (by norm_num) real_li_three_lower),
    real_li_ionization_bound_le_four⟩

end W4Ionization.Unconditional
