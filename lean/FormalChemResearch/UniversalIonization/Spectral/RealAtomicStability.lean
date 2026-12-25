module

public import FormalChemResearch.UniversalIonization.Hamiltonian.Charge
public import FormalChemResearch.UniversalIonization.Spectral.RealHPSGroundVirial

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional

open OAI.CoulombAtom RealHamiltonian MeasureTheory

private theorem energy_shell_lower (Z N : ℕ) (hZ : 1 ≤ Z) :
    -(11449 / 10000 : ℝ) * (Z : ℝ) ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 3) ≤ E Z N := by
  rw [E_eq_variational, energy]
  split
  · subst N
    simp
  next hn =>
    refine le_csInf (formValues_nonempty Z N) ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    have hz : 0 < (Z : ℝ) := Nat.cast_pos.mpr hZ
    have hf := real_hydrogen_shell_filling (Nat.one_le_iff_ne_zero.mpr hn) hψ.sobolevFermion hz
    have hm : formMass ψ = 1 := hψ.2.2.2.2.1
    rw [hm, mul_one] at hf
    rw [formEnergy_parts]
    refine hf.trans (le_add_of_nonneg_right ?_)
    unfold formRepulsion
    refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => ?_
    split
    · exact integral_nonneg fun _ => div_nonneg (sq_nonneg _) (norm_nonneg _)
    · exact le_rfl

-- The variational plateau starts at 2Z + 1. The sharp Lieb step includes 2Z.
private theorem energy_eq_lieb_min (Z N : ℕ) (hZ : 1 ≤ Z) :
    E Z N = E Z (min N (2 * Z)) := by
  by_cases hn : N ≤ 2 * Z
  · rw [min_eq_left hn]
  rw [min_eq_right (le_of_not_ge hn)]
  calc
    E Z N = E Z (2 * Z + 1) := by
      rw [E_eq_variational, E_eq_variational]
      exact quantum_energy_plateau Z N (by omega)
    _ = E Z (2 * Z) := by
      simpa only [Nat.add_sub_cancel] using
        energy_eq_at_lieb_bound Z (2 * Z + 1) hZ (by push_cast; exact le_rfl)

theorem real_atomic_stability_Z73 (Z N : ℕ) (hZ : 1 ≤ Z) :
    -(11449 / 10000 : ℝ) * (Z : ℝ) ^ 2 * (min N (2 * Z) : ℝ) ^ ((1 : ℝ) / 3) ≤
      E Z N := by
  rw [energy_eq_lieb_min Z N hZ]
  simpa only [Nat.cast_min, Nat.cast_mul, Nat.cast_ofNat] using
    energy_shell_lower Z (min N (2 * Z)) hZ

theorem real_ground_kinetic_Z73 (Z N : ℕ) (hZ : 1 ≤ Z) (hN : 1 ≤ N)
    (h : HasEigenLeThreshold Z N) :
    ∃ F : fermionGraph N,
      ‖fermionGraphValue N F‖ ^ 2 = 1 ∧
      formKinetic (graphFormVector F) = -E Z N ∧
      formKinetic (graphFormVector F) ≤
        (11449 / 10000 : ℝ) * (Z : ℝ) ^ 2 * (min N (2 * Z) : ℝ) ^ ((1 : ℝ) / 3) := by
  obtain ⟨F, hn, _, _, he, hv, hm, _⟩ := normalized_threshold_ground_state hZ hN h
  have ht : formKinetic (graphFormVector F) = -E Z N := by
    rw [formEnergy_parts] at he
    linarith only [he, ground_state_virial (Nat.cast_nonneg Z) hN hm hv]
  refine ⟨F, hn, ht, ?_⟩
  rw [ht, neg_le]
  simpa only [neg_mul] using real_atomic_stability_Z73 Z N hZ

end AtomicIonization.Unconditional
