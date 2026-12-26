module

public import FormalChemResearch.UniversalIonization.Hamiltonian.Atom
public import FormalChemResearch.UniversalIonization.Operator.Variational.ActualSectorPlateau

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.RealHamiltonian

open MeasureTheory OAI.CoulombAtom

private theorem energy_charge_antitone {z w : ℝ} (hz : 0 ≤ z) (hzw : z ≤ w) (N : ℕ) :
    energy w N ≤ energy z N := by
  by_contra! h
  obtain ⟨F, hn, he⟩ := quantum_sector_near_minimizer z N (sub_pos.mpr h)
  rw [add_comm, sub_add_cancel] at he
  have hw := energy_le_form (hz.trans hzw) (graphFormVector_admissible F hn)
  have hmono : formEnergy w (graphFormVector F) ≤ formEnergy z (graphFormVector F) := by
    unfold formEnergy
    gcongr
  exact (not_lt_of_ge (hw.trans hmono)) he

/-- A strict gap persists at slightly smaller positive charge, including when
the original integer charge lies exactly at the particle bound. -/
theorem energy_eq_at_lieb_bound (Z N : ℕ) (hZ : 1 ≤ Z) (hN : 2 * (Z : ℝ) + 1 ≤ N) :
    E Z N = E Z (N - 1) := by
  cases N with
  | zero =>
    simp at hN
    linarith [Nat.cast_nonneg (α := ℝ) Z]
  | succ n =>
    rw [E_eq_variational, E_eq_variational]
    simp only [Nat.succ_sub_one]
    apply le_antisymm (quantum_energy_antitone (Nat.cast_nonneg Z) (Nat.le_succ n))
    by_contra! h
    obtain ⟨F, hn, hf⟩ := quantum_sector_near_minimizer (Z : ℝ) (n+1) (sub_pos.mpr h)
    rw [add_comm (energy (Z : ℝ) (n+1)), sub_add_cancel] at hf
    let ψ := graphFormVector F
    let A := ∑ s, ∑ i, ∫ x, ‖ψ.value s x‖ ^ 2 / ‖x i‖
    have ha : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => div_nonneg (sq_nonneg _) (norm_nonneg _)
    let δ := min ((Z : ℝ) / 2) ((energy Z n - formEnergy Z ψ) / (2 * (A + 1)))
    have hpos : 0 < (Z : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hZ
    have hδ : 0 < δ := lt_min (by positivity) (div_pos (sub_pos.mpr hf) (by positivity))
    have hz : 0 ≤ (Z : ℝ) - δ := by
      have := min_le_left ((Z : ℝ) / 2) ((energy Z n - formEnergy Z ψ) / (2 * (A + 1)))
      dsimp only [δ]
      linarith
    have hsmall := (le_div_iff₀ (show 0 < 2 * (A + 1) by positivity)).mp
      (min_le_right ((Z : ℝ) / 2) ((energy Z n - formEnergy Z ψ) / (2 * (A + 1))))
    change δ * (2 * (A + 1)) ≤ energy Z n - formEnergy Z ψ at hsmall
    have hshift : formEnergy ((Z : ℝ) - δ) ψ = formEnergy Z ψ + δ * A := by
      unfold formEnergy A
      ring
    have htrial : energy ((Z : ℝ) - δ) (n+1) < energy Z n := by
      apply lt_of_le_of_lt (energy_le_form hz (graphFormVector_admissible F hn))
      change formEnergy ((Z : ℝ) - δ) ψ < _
      rw [hshift]
      nlinarith [mul_nonneg hδ.le ha]
    have hg := htrial.trans_le (energy_charge_antitone hz (sub_le_self _ hδ.le) n)
    have hb := quantum_strict_binding_particle_bound hz hg
    push_cast at hN
    linarith

end AtomicIonization.RealHamiltonian
