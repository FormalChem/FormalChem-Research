module

public import FormalChemResearch.PerdewSunFx.Diagonal

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

open Polynomial
noncomputable section

@[expose] def argument (z : ℝ) := (z^2+1)/(2*z)

private theorem normalize_term (z : ℝ) (hz : 0 < z) (i j : ℕ) (h : i+j+4 ≤ 258) :
    (z+1)^(2*(i+2)) * (-((z-1)^2))^(j+2) * (4*z)^(258-(i+j+4)) =
    (1+argument z)^(i+2) * (1-argument z)^(j+2) * 2^(258-(i+j+4)) * (2*z)^258 := by
  have ha : (z+1)^2 = (1+argument z)*(2*z) := by unfold argument; field_simp; ring
  have hb : -((z-1)^2) = (1-argument z)*(2*z) := by unfold argument; field_simp; ring
  rw [pow_mul,ha,hb,mul_pow (1+argument z) (2*z),mul_pow (1-argument z) (2*z),
    show (4*z) = 2*(2*z) by ring,mul_pow 2 (2*z)]
  have he : (2*z)^258 = (2*z)^(i+2)*(2*z)^(j+2)*(2*z)^(258-(i+j+4)) := by
    rw [← pow_add,← pow_add,show i+2+(j+2)+(258-(i+j+4)) = 258 by omega]
  rw [he]
  ac_rfl

theorem slab_value {i j : ℕ} (hi : i < 128) (hj : j < 128) (k : ℕ) :
    (slabEntry i j k:ℝ) = (cleared i j k (momentMatrix factors i j):ℝ) *
      (tensor i j).eval (argument zBase) * (2*(zBase:ℝ))^258 := by
  have h := normalize_term (zBase:ℝ) (by unfold zBase; positivity) i j (by omega)
  rw [pow_mul] at h
  simp only [slabEntry,plusZ,minusZ,cleared,tensor,eval_mul,eval_pow,eval_add,eval_one,
    eval_X,eval_sub,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_pow,
    Int.cast_one,Int.cast_ofNat,Int.cast_natCast]
  linear_combination ((momentMatrix factors i j : ℝ) * ((i+j+4).choose (k+1):ℝ)) * h

theorem packed_value (k : ℕ) :
    (aggregate (diagonals lines128) k 255:ℝ) =
      angularScale factors (argument zBase) k * denominator * (2*(zBase:ℝ))^258 := by
  have hd : (denominator:ℝ) ≠ 0 := by unfold denominator; positivity
  rw [aggregate_eq,← angularPoly_eval,integer_expansion]
  simp only [eval_finsetSum,eval_mul,eval_C,Int.cast_sum,sum_mul]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [slab_value (mem_range.mp hi) (mem_range.mp hj)]
  field_simp

end

end FormalChemResearch.PerdewSunFx.D128
