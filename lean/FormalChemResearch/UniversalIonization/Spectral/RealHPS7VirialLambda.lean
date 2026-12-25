module

public import FormalChemResearch.UniversalIonization.Spectral.RealAtomicStability
public import FormalChemResearch.UniversalIonization.Spectral.RealHPSKinetic

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.HPS7Virial

open OAI.CoulombAtom RealHamiltonian

noncomputable section

attribute [local irreducible] graphComponent graphFormVector fermionGraph
  fermionGraphValue energy formEnergy E
set_option maxHeartbeats 800000

variable {N : ℕ}

def root (n : ℕ) := (n : ℝ) ^ ((1 : ℝ) / 3)

theorem root_pos (hn : 0 < N) : 0 < root N :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _

theorem root_cube (n : ℕ) : root n ^ 3 = n := by
  rw [root, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num

abbrev fill : ℝ := 2 * (11449 / 10000)
abbrev cost : ℝ := 7521 / 3200 * fill

/-- The filling parameter can be chosen independently of the charge, on the
same ground state on which the dilation identity is applied. -/
theorem virial_lambda {Z l : ℝ} (hZ : 0 ≤ Z) (hN : 1 ≤ N) (hl : 0 < l)
    {F : fermionGraph N} (hm : formMass (graphFormVector F) = 1)
    (he : formEnergy Z (graphFormVector F) = energy Z N) :
    (2*l-Z) * formNuclear (graphFormVector F) + formRepulsion (graphFormVector F) ≤
      fill * l^2 * root N := by
  have hf := real_hydrogen_shell_filling hN (graphFormVector_sobolev F) hl
  rw [hm] at hf
  unfold fill root
  linarith only [hf, ground_state_virial hZ hN hm he]

theorem cut_virial_lambda {Z l : ℝ} (hZ : 0 < Z) (hN : 1 ≤ N) (hl : Z ≤ 2*l)
    {F : fermionGraph N} (hm : formMass (graphFormVector F) = 1)
    (he : formEnergy Z (graphFormVector F) = energy Z N) (k : ℕ) :
    (2*l-Z) * formNuclear (graphFormVector (cutState F k)) +
        formRepulsion (graphFormVector (cutState F k)) ≤ fill * l^2 * root N :=
  (add_le_add (mul_le_mul_of_nonneg_left (hps_cut_nuclear_le F k) (sub_nonneg.mpr hl))
    (hps_cut_repulsion_le F k)).trans (virial_lambda hZ.le hN (by linarith) hm he)

private theorem ratio_arithmetic {A B D Z L ε δ : ℝ} (hd : 0 < D)
    (hp : A ≤ Z * D + 7521/3200 * B + ε)
    (hr : B / D ≤ 1 / L) (hc : |ε| / D < δ) :
    A / D ≤ Z + 7521/3200 / L + δ := by
  have h := div_le_div_of_nonneg_right hp hd.le
  rw [add_div, add_div, mul_div_cancel_right₀ _ hd.ne', mul_div_assoc] at h
  have he := (div_le_div_of_nonneg_right (le_abs_self ε) hd.le).trans_lt hc
  rw [div_eq_mul_one_div (7521/3200 : ℝ)]
  linarith only [h, hr, he]

theorem cut_ratio {Z : ℕ} {F : fermionGraph N} (hw : WeakEigen Z (E Z N) F)
    (ht : E Z N ≤ E Z (N-1)) (k : ℕ) {L δ : ℝ} (hL : 0 < L)
    (hs : N * ‖fermionGraphValue N (cutState F k)‖ ^ 2 * L ^ 2 < hpsMomentAt 2 (cutState F k))
    (hd : 0 < hpsDenominator F k) (hc : |hpsCutError F k| / hpsDenominator F k < δ) :
    hpsRatio (cutState F k) ≤ Z + 7521/3200 / L + δ :=
  ratio_arithmetic hd (hps_power_removal hw ht k) (hps_moment_ratio_le F k hL hs hd) hc

end
end AtomicIonization.Unconditional.HPS7Virial
