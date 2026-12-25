module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Bound
public import FormalChemResearch.UniversalIonization.Hamiltonian.HeliumBridge
public import FormalChemResearch.UniversalIonization.Spectral.RealHeTempleMain

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open RealHamiltonian

theorem real_he_exact_Nc_eq_two :
    E 2 2 < E 2 1 ∧ ∀ N : ℕ, 3 ≤ N → E 2 N = E 2 (N - 1) ∧ ¬ HasEigenLeThreshold 2 N :=
  ⟨real_helium_neutral_binds, real_he_ionization_bound_le_two⟩

end AtomicIonization.Unconditional
