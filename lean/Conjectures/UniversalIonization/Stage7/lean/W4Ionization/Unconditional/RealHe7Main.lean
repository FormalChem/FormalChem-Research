import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHe7Bound
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.HeliumBridge
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealHeTempleMain

namespace W4Ionization.Unconditional
open RealHamiltonian

theorem real_he_exact_Nc_eq_two :
    E 2 2 < E 2 1 ∧ ∀ N : ℕ, 3 ≤ N → E 2 N = E 2 (N - 1) ∧ ¬ HasEigenLeThreshold 2 N :=
  ⟨real_helium_neutral_binds, real_he_ionization_bound_le_two⟩

end W4Ionization.Unconditional
