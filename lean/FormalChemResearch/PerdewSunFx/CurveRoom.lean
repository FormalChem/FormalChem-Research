module

public import FormalChemResearch.PerdewSunFx.CurveValue

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks
open Axis Partition

@[expose] def small (a : Cap) (v : Bool) (i j : ℕ) : ℤ :=
  (a.c:ℤ) + a.dx*(30*(i:ℤ)) + (if i = 2 then (a.dd:ℤ)*60*59 else 0) +
    a.dy*(if v then 60-60*(j:ℤ) else 60*(j:ℤ))

@[expose] def radCap (a : Cap) (v : Bool) (p : Edge) (i j : ℕ) :=
  liftInt 3 (2^40+p.1) (2^40+p.2)
    (liftInt 2 (2^40-p.1) (2^40-p.2) (fun k => small a v k j)) i

@[expose] def angCap (q : Edge) (v : Bool) (f : ℕ → ℤ) :=
  liftInt 1 (axisPair q v).1 (axisPair q v).2 f

@[expose] def clear (p q : Edge) (v : Bool) (a : Cap) :=
  (List.range 5).all fun i => (List.range 3).all fun j =>
    decide (3 * angCap q v (radCap a v p i) j ≤
      2*2^44*12*2^80*angCap q (!v) (fun _ => 1) j)

theorem small_mean (a : Cap) (v : Bool) (x y : ℝ) :
    blendGrid 2 1 (small a v) x y = model a v x y := by
  cases v <;> norm_num [blendGrid,blendRow,Finset.sum_range_succ,basisWeight,
    Nat.choose,small,model] <;> ring

theorem rad_mean (a : Cap) (v : Bool) (p : Edge) (x y : ℝ) :
    blendGrid 4 1 (radCap a v p) x y =
      12*2^80*(1-interpolate p x)*(1+interpolate p x)*model a v x y := by
  rw [← small_mean]
  unfold blendGrid
  rw [blend_swap,blend_swap 2]
  have he (j : ℕ) : blendRow 4 x (fun i => (radCap a v p i j:ℝ)) =
      12*2^80*(1-interpolate p x)*(1+interpolate p x)*
        blendRow 2 x (fun i => (small a v i j:ℝ)) := by
    unfold radCap
    rw [liftInt_value,liftInt_value]
    push_cast
    unfold interpolate
    ring
  simp only [he]
  simpa using blend_affine 1 y (12*2^80*(1-interpolate p x)*(1+interpolate p x)) 0
    (fun j => blendRow 2 x (fun i => (small a v i j:ℝ)))

theorem ang_mean (q : Edge) (v : Bool) (y : ℝ) (f : ℕ → ℤ) :
    blendRow 2 y (fun j => (angCap q v f j:ℝ)) =
      2*2^40*(if v then interpolate q y else 1)*blendRow 1 y (fun j => (f j:ℝ)) := by
  unfold angCap
  rw [liftInt_value]
  cases v <;> simp only [axisPair,interpolate,Bool.false_eq_true,↓reduceIte] <;> push_cast <;> ring

theorem clear_mean {p q : Edge} {v : Bool} {a : Cap} (h : clear p q v a = true)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    let r := interpolate p x
    let u := interpolate q y
    3*(if v then u else 1)*(1-r)*(1+r)*model a v x y ≤ 2*2^44*(if v then 1 else u) := by
  have hg (i : ℕ) (hi : i ≤ 4) :
      3*blendRow 2 y (fun j => (angCap q v (radCap a v p i) j:ℝ)) ≤
      2*2^44*12*2^80*blendRow 2 y (fun j => (angCap q (!v) (fun _ => 1) j:ℝ)) := by
    have mul (c : ℝ) (f : ℕ → ℝ) :
        c*blendRow 2 y f = blendRow 2 y (fun j => c*f j) := by
      simpa using (blend_affine 2 y c 0 f).symm
    rw [mul,mul]
    apply blend_mono 2 hy
    intro j hj
    exact_mod_cast (of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp h i (List.mem_range.mpr (by omega))) j (List.mem_range.mpr (by omega))))
  simp only [ang_mean,Int.cast_one,blend_const,mul_one] at hg
  have hb := blend_mono 4 hx hg
  have H (c d : ℝ) (f : ℕ → ℝ) :
      blendRow 4 x (fun i => c*(d*f i)) = c*d*blendRow 4 x f := by
    simp only [blendRow,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [H,blend_const] at hb
  have he := rad_mean a v p x y
  unfold blendGrid at he
  rw [he] at hb
  cases v <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte] at hb ⊢ <;>
    linear_combination hb / (24*2^120)

end Blocks

end FormalChemResearch.PerdewSunFx.D128
