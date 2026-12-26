module

public import FormalChemResearch.PerdewSunFx.Surface

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

noncomputable section

/-- Multiply a Bernstein curve by the linear interpolation from l to h.
The new row has one additional degree. -/
@[expose] def liftLine (n : ℕ) (l h : ℝ) (f : ℕ → ℝ) (k : ℕ) :=
  (((n+1-k:ℕ):ℝ)*l*f k + k*h*f (k-1)) / (n+1)

theorem lift_value (n : ℕ) (l h x : ℝ) (f : ℕ → ℝ) :
    blendRow (n+1) x (liftLine n l h f) = ((1-x)*l+x*h) * blendRow n x f := by
  have he (i : ℕ) (hi : i ≤ n) : basisWeight (n+1) x i * ((n+1-i:ℕ):ℝ) =
      (1-x)*basisWeight n x i * (n+1) := by
    have hc : ((n+1).choose i:ℝ) * ((n+1-i:ℕ):ℝ) = n.choose i*((n:ℝ)+1) := by
      exact_mod_cast (Nat.choose_mul_succ_eq n i).symm
    rw [basisWeight,basisWeight,show n+1-i = n-i+1 by omega,pow_succ (1-x)]
    rw [show n+1-i = n-i+1 by omega] at hc
    linear_combination x^i*(1-x)^(n-i)*(1-x)*hc
  have hr (i : ℕ) : basisWeight (n+1) x (i+1) * (↑(i+1:ℕ):ℝ) =
      x*basisWeight n x i*(n+1) := by
    have hc : ((n+1).choose (i+1):ℝ)*((i+1:ℕ):ℝ) = (n+1:ℝ)*n.choose i := by
      exact_mod_cast (Nat.add_one_mul_choose_eq n i).symm
    rw [basisWeight,basisWeight,pow_succ x,Nat.add_sub_add_right]
    linear_combination x^(i+1)*(1-x)^(n-i)*hc
  unfold blendRow liftLine
  simp only [add_div,mul_add,sum_add_distrib]
  rw [sum_range_succ,sum_range_succ' (fun i =>
    basisWeight (n+1) x i * ((i:ℝ)*h*f (i-1)/(n+1))) (n+1),add_mul,mul_sum,mul_sum]
  simp only [Nat.sub_self,Nat.cast_zero,zero_mul,zero_div,mul_zero,add_zero,Nat.add_sub_cancel]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    field_simp
    linear_combination l*f i * he i (Nat.le_of_lt_succ (mem_range.mp hi))
  · refine sum_congr rfl fun i _ => ?_
    field_simp
    linear_combination h*f i * hr i

theorem blend_const (n : ℕ) (x a : ℝ) : blendRow n x (fun _ => a) = a := by
  rw [blendRow,← sum_mul,weight_sum,one_mul]

theorem blend_linear (n : ℕ) (x a b : ℝ) (f g : ℕ → ℝ) :
    blendRow n x (fun i => a*f i + b*g i) = a*blendRow n x f + b*blendRow n x g := by
  simp only [blendRow,mul_add,sum_add_distrib,mul_sum]
  congr 1 <;> refine sum_congr rfl fun i _ => by ring

theorem blend_swap (n m : ℕ) (x y : ℝ) (f : ℕ → ℕ → ℝ) :
    blendRow n x (fun i => blendRow m y (f i)) =
    blendRow m y (fun j => blendRow n x (fun i => f i j)) := by
  simp only [blendRow,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

end

@[expose] def liftInt (n : ℕ) (l h : ℤ) (f : ℕ → ℤ) (k : ℕ) :=
  ((n+1-k:ℕ):ℤ)*l*f k + k*h*f (k-1)

theorem liftInt_value (n : ℕ) (l h : ℤ) (x : ℝ) (f : ℕ → ℤ) :
    blendRow (n+1) x (fun i => (liftInt n l h f i:ℝ)) =
      (n+1:ℝ)*((1-x)*l+x*h) * blendRow n x (fun i => (f i:ℝ)) := by
  rw [mul_assoc,← lift_value]
  simp only [liftInt,blendRow,liftLine,mul_sum,Int.cast_add,Int.cast_mul,Int.cast_natCast]
  refine sum_congr rfl fun i _ => ?_
  field_simp

end FormalChemResearch.PerdewSunFx.D128
