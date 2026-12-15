import Donors
import WalkBridge
namespace RefinedBMV.Phase5R5
open Phase5R3 Phase5R3.Mirror
noncomputable section
set_option maxHeartbeats 12000000

private theorem s₁ (n : ℕ) (a : V) (i j k l : Idx) (_ : j < i) :
    slots n a i j k l = slots n a j i k l := by
  rw [slots, slots, ← deltaKernel_perm n 4 ![a i,a j,a k,a l] (Equiv.swap 0 1)]
  congr 1; funext t; fin_cases t <;> simp [Equiv.swap_apply_def]

private theorem s₂ (n : ℕ) (a : V) (i j k l : Idx) (_ : k < j) :
    slots n a i j k l = slots n a i k j l := by
  rw [slots, slots, ← deltaKernel_perm n 4 ![a i,a j,a k,a l] (Equiv.swap 1 2)]
  congr 1; funext t; fin_cases t <;> simp [Equiv.swap_apply_def]

private theorem s₃ (n : ℕ) (a : V) (i j k l : Idx) (_ : l < k) :
    slots n a i j k l = slots n a i j l k := by
  rw [slots, slots, ← deltaKernel_perm n 4 ![a i,a j,a k,a l] (Equiv.swap 2 3)]
  congr 1; funext t; fin_cases t <;> simp [Equiv.swap_apply_def]

theorem border_swap01 (n : ℕ) (a : V) (x y z : ℝ) :
    borderPoly (slots n ![a 1,a 0,a 2]) x z y = borderPoly (slots n a) x y z := by
  let σ : Idx → Idx := ![1,0,2]
  have e : slots n ![a 1,a 0,a 2] = fun i j k l => slots n a (σ i) (σ j) (σ k) (σ l) := by
    have he : ![a 1,a 0,a 2] = a ∘ σ := by funext i; fin_cases i <;> rfl
    rw [he]; rfl
  rw [e]
  simp (disch := decide) only [borderPoly, q014, q023, q032, q041, q104, q113, q122, q131, q140, q203, q212, q221, q230, q302, q311, q320, q401, q410, σ,
    Matrix.cons_val, s₁, s₂, s₃]
  ring

theorem border_swap12 (n : ℕ) (a : V) (x y z : ℝ) :
    borderPoly (slots n ![a 0,a 2,a 1]) y x z = borderPoly (slots n a) x y z := by
  let σ : Idx → Idx := ![0,2,1]
  have e : slots n ![a 0,a 2,a 1] = fun i j k l => slots n a (σ i) (σ j) (σ k) (σ l) := by
    have he : ![a 0,a 2,a 1] = a ∘ σ := by funext i; fin_cases i <;> rfl
    rw [he]; rfl
  rw [e]
  simp (disch := decide) only [borderPoly, q014, q023, q032, q041, q104, q113, q122, q131, q140, q203, q212, q221, q230, q302, q311, q320, q401, q410, σ,
    Matrix.cons_val, s₁, s₂, s₃]
  ring

end
end RefinedBMV.Phase5R5
