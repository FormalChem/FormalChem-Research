module

public import FormalChemResearch.UniversalIonization.Critical

public import FormalChemResearch.UniversalIonization.Hamiltonian.Atom
public import FormalChemResearch.UniversalIonization.Shell.AdaptiveShell67
public import FormalChemResearch.UniversalIonization.Neutrality.Scales

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Screening.Refined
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
  apply UniversalIonization.small_charges (by exact_mod_cast hz)
  rw [← (UniversalIonization.dictionary (Nat.cast_nonneg Z)).2.2.2]
  exact h

theorem critical_of_eigen {L : ℝ} (hl : (Z:ℝ) ≤ L)
    (threshold : ∀ n : ℕ, Z < n → ¬ HasEigenLeThreshold Z n → E Z n = E Z (n-1))
    (bound : ∀ n : ℕ, HasEigenLeThreshold Z n → (n:ℝ) ≤ L) :
    (criticalNumber E Z : ℝ) ≤ L := by
  exact UniversalIonization.critical_of_eigen hl bound threshold

theorem strict_gain (hz : 1 ≤ Z) :
    (Z:ℝ) + 160 * (Z:ℝ)^((6:ℝ)/7) < Z + (16077/100) * (Z:ℝ)^((6:ℝ)/7) ∧
    (Z:ℝ) + (16077/100) * (Z:ℝ)^((6:ℝ)/7) < Z + 180 * (Z:ℝ)^((8:ℝ)/9) := by
  exact UniversalIonization.strict_gain (by exact_mod_cast hz)

end
end AtomicIonization.Unconditional.Screening.Refined
