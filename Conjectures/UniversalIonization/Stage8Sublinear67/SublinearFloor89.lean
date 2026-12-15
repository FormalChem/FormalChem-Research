import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace W4Ionization.Unconditional.Screening

noncomputable def uniformExponent (ρ ν : ℝ) : ℝ :=
  (1 / 2) * max (max (11 / 6 - ρ) (5 / 3 + ρ)) (max (4 / 3 + 2 * ν) (2 - ν))

theorem uniform_floor (ρ ν : ℝ) : 8 / 9 ≤ uniformExponent ρ ν := by
  unfold uniformExponent
  generalize h : max (max (11 / 6 - ρ) (5 / 3 + ρ)) (max (4 / 3 + 2 * ν) (2 - ν)) = m
  have hν := max_le_iff.mp (max_le_iff.mp h.le).2
  linarith only [hν.1, hν.2]

theorem uniform_minimizers (ρ ν : ℝ) :
    uniformExponent ρ ν = 8 / 9 ↔ 1 / 18 ≤ ρ ∧ ρ ≤ 1 / 9 ∧ ν = 2 / 9 := by
  rw [le_antisymm_iff, and_iff_left (uniform_floor ρ ν)]
  unfold uniformExponent
  rw [show (8 / 9 : ℝ) = 1 / 2 * (16 / 9) by norm_num,
    mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 1 / 2)]
  simp only [max_le_iff]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, rfl⟩
    exact ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩

theorem uniform_floor_attained : uniformExponent (1 / 18) (2 / 9) = 8 / 9 :=
  (uniform_minimizers _ _).mpr (by norm_num)

end W4Ionization.Unconditional.Screening
