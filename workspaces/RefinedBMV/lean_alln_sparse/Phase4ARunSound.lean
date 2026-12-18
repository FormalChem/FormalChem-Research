import Phase4AWordRun
import Mathlib.Tactic

namespace RefinedBMV.AllNCubic.Interior

theorem phase4a_shift_eq (x : Int) (n : Nat) : Phase4A.shift x n = x * 2^n := by
  unfold Phase4A.shift
  rw [Nat.shiftLeft_eq]
  push_cast
  by_cases h : x < 0
  · simp [h,abs_of_neg h]
  · simp [h,abs_of_nonneg (le_of_not_gt h)]

theorem Phase4ARun.join_packed (a b : Phase4ARun) :
    (a.join b).packed = a.packed+b.packed := by
  simp only [packed,join,phase4a_shift_eq,add_mul,mul_assoc,← pow_add]
  rw [show 44*(a.first-min a.first b.first)+44*min a.first b.first=44*a.first by omega,
    show 44*(b.first-min a.first b.first)+44*min a.first b.first=44*b.first by omega]

private theorem leaf_sum (s n : Nat) (h : n ≤ 1) :
    (phase4aRunLeaf s n).packed = ((List.range' s n).map fun i => phase4aWordCoefficient (phase4aOrigWord i) *
        ((2:ℤ)^44)^phase4aPosition (phase4aOrigWord i)).sum := by
  rcases (show n=0 ∨ n=1 by omega) with rfl|rfl <;>
    simp [phase4aRunLeaf,phase4aRunWord,Phase4ARun.packed,phase4a_shift_eq,List.range',pow_mul]

private theorem aux_sum (fuel s n : Nat) (h : n ≤ fuel+1) :
    (phase4aRunAux fuel s n).packed = ((List.range' s n).map fun i => phase4aWordCoefficient (phase4aOrigWord i) *
        ((2:ℤ)^44)^phase4aPosition (phase4aOrigWord i)).sum := by
  induction fuel generalizing s n with
  | zero => exact leaf_sum s n h
  | succ f ih =>
    rw [phase4aRunAux]
    split
    · exact leaf_sum _ _ (by omega)
    · rw [Phase4ARun.join_packed,ih _ _ (by omega),ih _ _ (by omega),
        ← List.sum_append,← List.map_append,List.range'_append_1]
      rw [show n/2+(n-n/2)=n by omega]

theorem phase4a_run_as_sum (s n : Nat) :
    (phase4aRun s n).packed =
    ((List.range' s n).map fun i => phase4aWordCoefficient (phase4aOrigWord i) *
        ((2:ℤ)^44)^phase4aPosition (phase4aOrigWord i)).sum := aux_sum n s n (by omega)

end RefinedBMV.AllNCubic.Interior
