import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Atom
import Conjectures.UniversalIonization.Stage8Sublinear67.AdaptiveShell67
import Conjectures.UniversalIonization.Stage9Unconditional67.Scales

namespace W4Ionization.Unconditional.Screening.Refined
open RealHamiltonian
noncomputable section
set_option maxHeartbeats 800000
attribute [local irreducible] E H

def scale (Z : ℕ) := (Z:ℝ)^((1:ℝ)/42)

variable {Z : ℕ}

theorem scale_pos (hz : 1 ≤ Z) : 0 < scale Z :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hz) _

theorem powers (Z : ℕ) :
    (Z:ℝ) = scale Z ^ 42 ∧ (Z:ℝ)^((6:ℝ)/7) = scale Z ^ 36 ∧
    ((Z:ℝ)^((1:ℝ)/18))^33 = scale Z ^ 77 ∧
    ((Z:ℝ)^((1:ℝ)/18))^15 = scale Z ^ 35 ∧
    ((Z:ℝ)^((1:ℝ)/18))^24 = scale Z ^ 56 := by
  unfold scale
  simp only [← Real.rpow_mul_natCast (Nat.cast_nonneg Z)]
  norm_num

theorem large_scale (h : 50 ≤ scale Z ^ 3) :
    180 < (Z:ℝ)^((1:ℝ)/9) := by
  apply lt_of_pow_lt_pow_left₀ 9 (by positivity)
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg Z)]
  rw [show (1:ℝ)/9 * (↑(9:ℕ) : ℝ) = 1 by norm_num,Real.rpow_one,(powers Z).1]
  linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 50) h 14]

theorem small_scale (hz : 1 ≤ Z) (h : scale Z ^ 3 ≤ 50) :
    100000/94807 * (Z:ℝ) + 34/5 * (Z:ℝ)^((1:ℝ)/3) ≤
      Z + 160 * (Z:ℝ)^((6:ℝ)/7) := by
  have hu := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ Z by exact_mod_cast hz)
    (by norm_num : (1:ℝ)/3 ≤ 6/7)
  have hx := scale_pos hz
  have hb : (Z:ℝ) ≤ 2500 * (Z:ℝ)^((6:ℝ)/7) := by
    rw [(powers Z).2.1,(powers Z).1]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2)
      (pow_nonneg hx.le 36)]
  linarith only [hu,hb,Real.rpow_nonneg (Nat.cast_nonneg Z) ((6:ℝ)/7)]

-- Only the threshold implication is needed to pass from eigenvalues
-- to the Stage 8 supremum of strict bindings.
theorem critical_of_eigen {L : ℝ} (hl : (Z:ℝ) ≤ L)
    (threshold : ∀ n : ℕ, Z < n → ¬ HasEigenLeThreshold Z n → E Z n = E Z (n-1))
    (bound : ∀ n : ℕ, HasEigenLeThreshold Z n → (n:ℝ) ≤ L) :
    (criticalNumber E Z : ℝ) ≤ L := by
  let s := {n : ℕ | n = 0 ∨ E Z n < E Z (n-1)}
  have hs : s.Nonempty := ⟨0,Or.inl rfl⟩
  have hb : ∀ n ∈ s, (n:ℝ) ≤ L := by
    intro n hn
    rcases le_or_gt n Z with h|h
    · exact (show (n:ℝ) ≤ Z by exact_mod_cast h).trans hl
    rcases hn with hzero|he
    · omega
    apply bound n
    by_contra hno
    exact he.ne (threshold n h hno)
  exact hb _ (Nat.sSup_mem hs ⟨⌊L⌋₊,fun _ hn => Nat.le_floor (hb _ hn)⟩)

theorem strict_gain (hz : 1 ≤ Z) :
    (Z:ℝ) + 160 * (Z:ℝ)^((6:ℝ)/7) < Z + (16077/100) * (Z:ℝ)^((6:ℝ)/7) ∧
    (Z:ℝ) + (16077/100) * (Z:ℝ)^((6:ℝ)/7) < Z + 180 * (Z:ℝ)^((8:ℝ)/9) := by
  have hp : 0 < (Z:ℝ) := Nat.cast_pos.mpr hz
  have hu := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ Z by exact_mod_cast hz)
    (by norm_num : (6:ℝ)/7 ≤ 8/9)
  constructor <;> linarith only [hu,Real.rpow_pos_of_pos hp ((6:ℝ)/7)]

end
end W4Ionization.Unconditional.Screening.Refined
