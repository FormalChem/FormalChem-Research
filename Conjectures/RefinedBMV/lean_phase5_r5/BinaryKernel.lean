import Mathlib.Tactic.LinearCombination
import Homogeneous

namespace RefinedBMV.Phase5R5
open Phase5R3 Phase5R3.Mirror
noncomputable section

theorem choose2 (n : ℕ) : (Nat.choose (n+3) 2 : ℝ) = (n+3 : ℝ) * (n+2) / 2 := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.descFactorial_eq_factorial_mul_choose (n+3) 2)
  simp [Nat.descFactorial, Nat.factorial] at h
  linarith

theorem choose3 (n : ℕ) :
    6 * ((compositions n 4).card : ℝ) = ((n:ℝ)+1) * (n+2) * (n+3) := by
  rw [card_compositions n 4 (by decide)]
  have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.descFactorial_eq_factorial_mul_choose (n+3) 3)
  simp [Nat.descFactorial, Nat.factorial] at h
  change 6 * (Nat.choose (n+3) 3 : ℝ) = _
  linarith

theorem binary_homog (n : ℕ) (b : ℝ) :
    (b-1)^3 * homog n ![1,1,1,b] =
      b^(n+3) - 1 - (b-1)*(n+3 : ℝ) - (b-1)^2 * ((n+3 : ℝ)*(n+2)/2) ∧
    (b-1)^3 * homog n ![1,1,b,b] =
      (b-1)*(n+3 : ℝ)*(b^(n+2)+1) - 2*(b^(n+3)-1) ∧
    (b-1)^3 * homog n ![1,b,b,b] =
      (b-1)^2 * ((n+3 : ℝ)*(n+2)/2) * b^(n+1) -
        (b-1)*(n+3 : ℝ)*b^(n+2) + b^(n+3) - 1 := by
  have d₂ : (b-1) * homog (n+2) ![1,b] = b^(n+3) - 1 := by
    have h := homog_diff (n+2) ![1,b] 0 1
    change (b-1) * homog (n+2) ![1,b] =
      homog (n+3) (fun _ : Fin 1 => b) - homog (n+3) (fun _ : Fin 1 => 1) at h
    simpa [homog_const] using h
  have d₃ : (b-1) * homog (n+1) ![1,1,b] = homog (n+2) ![1,b] - ((n:ℝ)+3) := by
    have h := homog_diff (n+1) ![1,1,b] 0 2
    change (b-1) * homog (n+1) ![1,1,b] =
      homog (n+2) ![1,b] - homog (n+2) (fun _ : Fin 2 => 1) at h
    simpa [homog_const] using h
  have e₃ : (b-1) * homog (n+1) ![1,b,b] = ((n:ℝ)+3)*b^(n+2) - homog (n+2) ![1,b] := by
    have h := homog_diff (n+1) ![1,b,b] 0 2
    change (b-1) * homog (n+1) ![1,b,b] =
      homog (n+2) (fun _ : Fin 2 => b) - homog (n+2) ![1,b] at h
    simpa [homog_const] using h
  have f₄ := homog_diff n ![1,1,1,b] 0 3
  have g₄ := homog_diff n ![1,1,b,b] 0 3
  have h₄ := homog_diff n ![1,b,b,b] 0 3
  change (b-1) * homog n ![1,1,1,b] =
    homog (n+1) ![1,1,b] - homog (n+1) (fun _ : Fin 3 => 1) at f₄
  change (b-1) * homog n ![1,1,b,b] =
    homog (n+1) ![1,b,b] - homog (n+1) ![1,1,b] at g₄
  change (b-1) * homog n ![1,b,b,b] =
    homog (n+1) (fun _ : Fin 3 => b) - homog (n+1) ![1,b,b] at h₄
  rw [homog_const _ _ (by decide : 1 ≤ 3), one_pow, mul_one] at f₄
  rw [homog_const _ _ (by decide : 1 ≤ 3)] at h₄
  change (b-1) * _ = _ - (Nat.choose (n+3) 2 : ℝ) at f₄
  change (b-1) * _ = (Nat.choose (n+3) 2 : ℝ) * _ - _ at h₄
  rw [choose2] at f₄ h₄
  refine ⟨?_,?_,?_⟩
  · linear_combination (b-1)^2 * f₄ + (b-1) * d₃ + d₂
  · linear_combination (b-1)^2 * g₄ + (b-1) * e₃ - (b-1) * d₃ - 2 * d₂
  · linear_combination (b-1)^2 * h₄ - (b-1) * e₃ + d₂

end
end RefinedBMV.Phase5R5
