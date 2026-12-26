module

public import FormalChemResearch.PerdewSunFx.CurvedScan

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks
open Axis

theorem index_mean (n : ℕ) (x : ℝ) :
    blendRow (n+1) x (fun i => (i:ℝ)) = ((n:ℝ)+1)*x := by
  have h := liftInt_value n 0 1 x (fun _ => 1)
  simpa [liftInt,blend_const] using h

theorem second_mean (x : ℝ) :
    blendRow 60 x (fun i => (i:ℝ)*((i-1:ℕ):ℝ)) = 60*59*x^2 := by
  have h := liftInt_value 59 0 1 x (fun i => (i:ℤ))
  simp only [liftInt,Int.cast_mul,Int.cast_zero,mul_zero,zero_mul,zero_add,Int.cast_one,
    mul_one,Int.cast_natCast] at h
  rw [h,index_mean 58]
  norm_num
  ring

@[expose] noncomputable def model (a : Cap) (v : Bool) (x y : ℝ) :=
  (a.dy:ℝ)*(if v then 60-60*y else 60*y) +
    (a.dd*(60*59*x^2) + (a.dx*(60*x)+(a.c:ℝ)))

theorem curve_blend (a : Cap) (v : Bool) (x y : ℝ) :
    blendGrid 60 60 (fun i j => (capAt a v i j:ℤ)-2^81) x y =
      model a v x y - 2^44 - 220 := by
  have h₁ := index_mean 59 y
  have h₂ := index_mean 59 x
  norm_num at h₁ h₂
  have hc (i : ℕ) :
      blendRow 60 y (fun j => (((capAt a v i j:ℤ)-2^81:ℤ):ℝ)) =
        (a.dd:ℝ)*((i:ℝ)*((i-1:ℕ):ℝ)) +
          (a.dx*i + (a.c + (a.dy:ℝ)*(if v then 60-60*y else 60*y) - 2^44 - 220)) := by
    let e : ℝ := if v then -(a.dy:ℝ) else a.dy
    let b : ℝ := a.dd*((i:ℝ)*((i-1:ℕ):ℝ)) + (a.dx*i +
      (a.c+(a.dy:ℝ)*(if v then 60 else 0) - 2^44 - 220))
    trans blendRow 60 y (fun j => e*(j:ℝ) + b)
    · unfold blendRow
      refine sum_congr rfl fun j hj => congrArg _ ?_
      have hj' : j ≤ 60 := Nat.le_of_lt_succ (mem_range.mp hj)
      cases v <;> simp only [capAt,e,b,Bool.false_eq_true,↓reduceIte] <;>
        push_cast [Nat.cast_sub hj'] <;> norm_num <;> ring
    · rw [blend_affine,h₁]
      cases v <;> simp [e,b] <;> ring
  unfold blendGrid
  simp only [hc]
  have h (d : ℝ) (f g : ℕ → ℝ) : blendRow 60 x (fun i => d*f i + g i) =
      d*blendRow 60 x f + blendRow 60 x g := by simpa using blend_linear 60 x d 1 f g
  rw [h,second_mean,blend_affine,h₂]
  unfold model
  ring

theorem curve_upper {p q : Edge} {v : Bool} {xs ys : List ℤ} {a : Cap}
    (hx : Correct 130 false (radialPanel p) xs)
    (hy : Correct 130 true (pre (columns v q)) ys)
    (ok : curved a v xs ys = true) {x y : ℝ} (h₁ : x ∈ Set.Icc 0 1) (h₂ : y ∈ Set.Icc 0 1) :
    blendGrid 60 60 (gridEntry p q v) x y ≤ model a v x y - 2^44 - 220 := by
  rw [← curve_blend]
  exact blend_mono 60 h₁ fun i hi => blend_mono 60 h₂ fun j hj =>
    Int.cast_le.mpr (curved_le hx hy ok i hi j hj)

end Blocks

end FormalChemResearch.PerdewSunFx.D128
