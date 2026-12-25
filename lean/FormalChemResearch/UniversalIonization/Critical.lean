module

public import FormalChemResearch.UniversalIonization.Coulomb

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace UniversalIonization


def criticalNumber (E : ℕ → ℝ) : ℕ :=
  sSup {n : ℕ | n = 0 ∨ E n < E (n-1)}

theorem critical_of_eigen {E : ℕ → ℝ} {Z : ℕ} {L : ℝ} {eigen : ℕ → Prop}
    (hL : (Z : ℝ) ≤ L)
    (bound : ∀ n, eigen n → (n : ℝ) ≤ L)
    (flat : ∀ n, Z < n → ¬ eigen n → E n = E (n-1)) :
    (criticalNumber E : ℝ) ≤ L := by
  have h0 : 0 ≤ L := (Nat.cast_nonneg _).trans hL
  apply (Nat.cast_le.mpr _).trans (Nat.floor_le h0)
  unfold criticalNumber
  refine csSup_le ⟨0, Or.inl rfl⟩ ?_
  intro n hn
  change n = 0 ∨ E n < E (n-1) at hn
  apply Nat.le_floor
  by_cases h : n ≤ Z
  · exact (Nat.cast_le.mpr h).trans hL
  apply bound
  by_contra he
  exact (hn.resolve_left (by omega)).ne (flat n (by omega) he)

def scale42 (Z : ℝ) := Z ^ (1 / 42 : ℝ)

theorem scale_pow {Z : ℝ} (hz : 0 ≤ Z) (k : ℕ) :
    scale42 Z ^ k = Z ^ ((k : ℝ) / 42) := by
  rw [scale42, ← Real.rpow_mul_natCast hz]
  ring_nf

theorem dictionary {Z : ℝ} (hz : 0 ≤ Z) :
    scale42 Z ^ 42 = Z ∧ scale42 Z ^ 36 = Z ^ (6/7 : ℝ) ∧
    scale42 Z ^ 14 = Z ^ (1/3 : ℝ) ∧ scale42 Z ^ 3 = Z ^ (1/14 : ℝ) := by
  simp only [scale_pow hz]
  norm_num

theorem small_charges {Z : ℝ} (hz : 1 ≤ Z) (hs : Z ^ (1/14 : ℝ) ≤ 50) :
    100000 / 94807 * Z + 34 / 5 * Z ^ (1/3 : ℝ) ≤ Z + 160 * Z ^ (6/7 : ℝ) := by
  have hp : 0 ≤ Z := by linarith
  obtain ⟨h42, h36, _, h3⟩ := dictionary hp
  have hg := Real.rpow_le_rpow_of_exponent_le hz (show (1/3 : ℝ) ≤ 6/7 by norm_num)
  have hb : Z ≤ 2500 * Z ^ (6/7 : ℝ) := calc
    Z = (scale42 Z ^ 3) ^ 2 * scale42 Z ^ 36 := by
      rw [← pow_mul, ← pow_add]; exact h42.symm
    _ ≤ _ := by
      rw [h3, h36]
      have hh := pow_le_pow_left₀ (Real.rpow_nonneg hp _) hs 2
      exact mul_le_mul_of_nonneg_right (by norm_num at hh; exact hh) (by positivity)
  linarith only [hg, hb, hp]

theorem strict_gain {Z : ℝ} (hz : 1 ≤ Z) :
    Z + 160 * Z ^ (6/7 : ℝ) < Z + 16077 / 100 * Z ^ (6/7 : ℝ) ∧
    Z + 16077 / 100 * Z ^ (6/7 : ℝ) < Z + 180 * Z ^ (8/9 : ℝ) := by
  have hp : 0 < Z := by linarith
  have hg := Real.rpow_le_rpow_of_exponent_le hz (show (6/7 : ℝ) ≤ 8/9 by norm_num)
  constructor <;> linarith only [hg, Real.rpow_pos_of_pos hp (6/7)]

end UniversalIonization
