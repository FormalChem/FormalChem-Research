module

public import FormalChemResearch.PerdewSunFx.LinearLift

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

noncomputable section

theorem blend_next (n : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    blendRow (n+1) x f = (1-x)*blendRow n x f + x*blendRow n x (fun i => f (i+1)) := by
  have e : blendRow (n+1) x f = blendRow (n+1) x
      (fun i => liftLine n 1 0 f i + liftLine n 0 1 (fun j => f (j+1)) i) := by
    rw [blendRow,blendRow]
    refine sum_congr rfl fun i hi => ?_
    have h := Nat.le_of_lt_succ (mem_range.mp hi)
    congr 1
    simp only [liftLine,mul_one,mul_zero,zero_mul,add_zero,zero_add]
    cases i with
    | zero => push_cast; field_simp; ring
    | succ i =>
      rw [Nat.add_sub_cancel,Nat.cast_sub h]
      push_cast
      field_simp
      ring
  rw [e]
  have h := blend_linear (n+1) x 1 1 (liftLine n 1 0 f) (liftLine n 0 1 (fun j => f (j+1)))
  simpa only [one_mul,lift_value,mul_zero,mul_one,zero_add,add_zero] using h

theorem blend_reverse (n : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    blendRow n x (fun i => f (n-i)) = blendRow n (1-x) f := by
  rw [blendRow,blendRow,← sum_range_reflect (fun i => basisWeight n (1-x) i*f i)]
  refine sum_congr rfl fun i hi => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.add_sub_cancel,basisWeight,basisWeight,Nat.choose_symm h,
    Nat.sub_sub_self h,sub_sub_cancel,mul_comm (x^i)]

theorem blend_mono (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) {f g : ℕ → ℝ}
    (h : ∀ i ≤ n, f i ≤ g i) : blendRow n x f ≤ blendRow n x g := by
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (h i (Nat.le_of_lt_succ (mem_range.mp hi))) (weight_pos n hx i)

end

@[expose] def midpoint (f : ℕ → ℤ) (i : ℕ) := (f i + f (i+1))/2
@[expose] def west : ℕ → (ℕ → ℤ) → ℤ
  | 0, f => f 0
  | n+1, f => west n (midpoint f)

theorem west_bound (n : ℕ) (f : ℕ → ℤ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    blendRow n x (fun i => (west i f:ℝ)) ≤ blendRow n (x/2) (fun i => (f i:ℝ)) := by
  induction n generalizing f with
  | zero => simp [blendRow,basisWeight,west]
  | succ n ih =>
    rw [blend_next,blend_next n (x/2)]
    have h : blendRow n (x/2) (fun i => (midpoint f i:ℝ)) ≤
        (1/2)*blendRow n (x/2) (fun i => (f i:ℝ)) +
        (1/2)*blendRow n (x/2) (fun i => (f (i+1):ℝ)) := by
      rw [← blend_linear]
      apply blend_mono _ (by constructor <;> linarith [hx.1,hx.2])
      intro i _
      have he : 2 * midpoint f i ≤ f i + f (i+1) := by unfold midpoint; omega
      have hf : 2 * (midpoint f i:ℝ) ≤ f i + (f (i+1):ℝ) := by exact_mod_cast he
      linarith
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih f) (sub_nonneg.mpr hx.2))
      (mul_le_mul_of_nonneg_left ((ih (midpoint f)).trans h) hx.1)).trans_eq ?_
    ring

@[expose] def restrictRow (n : ℕ) (high : Bool) (f : ℕ → ℤ) (i : ℕ) :=
  if high then west (n-i) (fun j => f (n-j)) else west i f

@[expose] noncomputable def localHalf (high : Bool) (x : ℝ) :=
  if high then (1+x)/2 else x/2

theorem restrict_bound (n : ℕ) (high : Bool) (f : ℕ → ℤ)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    blendRow n x (fun i => (restrictRow n high f i:ℝ)) ≤
      blendRow n (localHalf high x) (fun i => (f i:ℝ)) := by
  cases high
  · exact west_bound n f hx
  · have h := west_bound n (fun j => f (n-j)) (x:=1-x)
      (by constructor <;> linarith [hx.1,hx.2])
    rw [blend_reverse n ((1-x)/2) (fun i => (f i:ℝ)),
      show 1-(1-x)/2 = (1+x)/2 by ring] at h
    rw [← blend_reverse n x (fun i => (west i (fun j => f (n-j)):ℝ))] at h
    exact h

end FormalChemResearch.PerdewSunFx.D128
