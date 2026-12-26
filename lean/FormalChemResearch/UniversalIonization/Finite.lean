module

public import FormalChemResearch.UniversalIonization.Critical
public import FormalChemResearch.UniversalIonization.Spectral.Hydride
public import FormalChemResearch.UniversalIonization.Spectral.RealHe7Main
public import FormalChemResearch.UniversalIonization.Spectral.RealLi7Main
public import FormalChemResearch.UniversalIonization.Spectral.Beryllium
public import FormalChemResearch.UniversalIonization.Spectral.RealHPS7FiniteMain
public import FormalChemResearch.UniversalIonization.Spectral.RealHPS7VirialUniform

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace UniversalIonization

open AtomicIonization.RealHamiltonian AtomicIonization.Unconditional

/-- Critical electron count for the self-adjoint spin-1/2 Coulomb operator. -/
noncomputable def ionizationNumber (Z : ℕ) : ℕ := criticalNumber (E Z)

attribute [local irreducible] E

theorem critical_le_of_plateau {Z k : ℕ}
    (h : ∀ n : ℕ, k+1 ≤ n → E Z n = E Z (n-1) ∧ ¬ HasEigenLeThreshold Z n) :
    ionizationNumber Z ≤ k := by
  unfold ionizationNumber criticalNumber
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  rintro n (rfl | hn)
  · exact Nat.zero_le _
  · exact le_of_not_gt fun hlt => hn.ne (h n hlt).1

theorem critical_eq_of_binding {Z k : ℕ} (hb : E Z k < E Z (k-1))
    (h : ∀ n : ℕ, k+1 ≤ n → E Z n = E Z (n-1) ∧ ¬ HasEigenLeThreshold Z n) :
    ionizationNumber Z = k := by
  unfold ionizationNumber criticalNumber
  apply IsGreatest.csSup_eq
  refine ⟨Or.inr hb, ?_⟩
  rintro n (rfl | hn)
  · exact Nat.zero_le _
  · exact le_of_not_gt fun hlt => hn.ne (h n hlt).1

theorem hydrogen : ionizationNumber 1 = 2 :=
  critical_eq_of_binding Hydride.exact_two.1 Hydride.exact_two.2

theorem helium : ionizationNumber 2 = 2 :=
  critical_eq_of_binding real_he_exact_Nc_eq_two.1 real_he_exact_Nc_eq_two.2

theorem lithium : ionizationNumber 3 = 4 :=
  critical_eq_of_binding real_li_exact_Nc_eq_four.1 real_li_exact_Nc_eq_four.2

theorem beryllium : ionizationNumber 4 ≤ 6 :=
  critical_le_of_plateau real_beryllium_ionization_bound_le_6

theorem boron : ionizationNumber 5 ≤ 8 :=
  critical_le_of_plateau real_boron_ionization_bound_le_8

theorem carbon : ionizationNumber 6 ≤ 9 :=
  critical_le_of_plateau real_carbon_ionization_bound_le_9

theorem nitrogen : ionizationNumber 7 ≤ 10 :=
  critical_le_of_plateau real_nitrogen_ionization_bound_le_10

theorem oxygen : ionizationNumber 8 ≤ 11 :=
  critical_le_of_plateau real_oxygen_ionization_bound_le_11

theorem fluorine : ionizationNumber 9 ≤ 12 :=
  critical_le_of_plateau real_fluorine_ionization_bound_le_12

theorem neon : ionizationNumber 10 ≤ 14 :=
  critical_le_of_plateau real_neon_ionization_bound_le_14

theorem tabulated_bound (useBall : Bool) (Z : ℕ) (hz : 1 ≤ Z) (hZ : Z ≤ 118) :
    ionizationNumber Z ≤ HPS7Witness.excluded useBall Z - 1 := by
  apply critical_le_of_plateau
  intro n hn
  exact real_ionization_bound_finite_table useBall Z n hz hZ (by omega)

theorem tantalum : ionizationNumber 73 ≤ 97 :=
  critical_le_of_plateau real_ionization_bound_Z73_le_97

theorem oganesson : ionizationNumber 118 ≤ 148 :=
  critical_le_of_plateau real_ionization_bound_Z118_le_148

end UniversalIonization
