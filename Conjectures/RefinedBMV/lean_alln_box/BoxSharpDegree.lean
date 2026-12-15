import BoxFlatBounds
import BoxExactInputs

namespace RefinedBMV.AllNCubic.Interior
open Finset Polynomial
noncomputable section

private theorem axis_order (r : ℤ) (cap k g u d : ℕ) :
    (boxIntPrefix d (boxAxisInt r cap k g u)).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr; intro j hj
  by_cases h : j≤d <;> simp [box_int_prefix_coeff,h,boxAxisInt,show ¬j+g≤k by omega]

private theorem atom_order (a : BoxAtom) (kb lb k d l : ℕ) :
    (a.intPlane kb lb k d l).natDegree ≤ k+l+a.epsDegree := by
  apply (natDegree_C_mul_le ..).trans
  apply (natDegree_mul_le ..).trans
  rw [natDegree_X_pow]
  apply Nat.add_le_add_right
  exact (natDegree_mul_le ..).trans (Nat.add_le_add (axis_order ..) (axis_order ..))

def BoxOrderBound (m : ℕ) (a : ℕ → BoxOuter) :=
  ∀ k l, ((a k).coeff l).natDegree ≤ k+l+m

theorem box_input_order (s : List BoxAtom) (kb lb d m : ℕ) (hs : ∀ a ∈ s, a.epsDegree≤m) :
    BoxOrderBound m (boxOuterInput s kb lb d) := by
  intro k l
  rw [boxOuterInput,box_column_coeff]
  split
  · induction s with
    | nil => simp [boxPlaneInt]
    | cons a t ih =>
      apply (natDegree_add_le ..).trans
      exact max_le ((atom_order a kb lb k d l).trans (Nat.add_le_add_left (hs a (by simp)) _))
        (ih (fun a ha => hs a (by simp [ha])))
  · simp

theorem box_line_order {a b : ℕ → BoxOuter} {m n : ℕ} (ha : BoxOrderBound m a) (hb : BoxOrderBound n b) :
    BoxOrderBound (m+n) (boxLine a b) := by
  intro k l
  rw [box_outer_line_coeff]
  apply natDegree_sum_le_of_forall_le; intro i hi
  apply natDegree_sum_le_of_forall_le; intro j hj
  have h := Nat.add_le_add (ha i j) (hb (k-i) (l-j))
  apply (natDegree_mul_le ..).trans
  apply h.trans
  have := mem_range.mp hi
  have := mem_range.mp hj
  omega

theorem box_full_order (kb lb d m : ℕ)
    (hs : ∀ a ∈ boxInputG++boxInputH++boxInputP++boxInputQ, a.epsDegree≤m) :
    BoxOrderBound (m+m+m) (boxFullOuter kb lb d) := by
  have g := box_input_order boxInputG kb lb d m (fun a ha => hs a (by simp [ha]))
  have h := box_input_order boxInputH kb lb d m (fun a ha => hs a (by simp [ha]))
  have p := box_input_order boxInputP kb lb d m (fun a ha => hs a (by simp [ha]))
  have q := box_input_order boxInputQ kb lb d m (fun a ha => hs a (by simp [ha]))
  intro k l
  rw [boxFullOuter,coeff_sub]
  exact (natDegree_sub_le ..).trans (max_le (box_line_order (box_line_order g g) h k l)
    (box_line_order (box_line_order p p) q k l))

/-- Recover a lane using only bounds on q columns strictly before it. -/
theorem box_flat_coeff_local (p : BoxOuter) (s l j : ℕ) (hj : j<s)
    (hd : ∀ i<l, (p.coeff i).natDegree<s) :
    (boxFlatten s p).coeff (s*l+j) = (p.coeff l).coeff j := by
  let n := max l p.natDegree
  rw [boxFlatten,eval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right l p.natDegree)),finsetSum_coeff,
    sum_eq_single l]
  · rw [←pow_mul]
    simpa [Nat.add_comm] using coeff_mul_X_pow (p.coeff l) (s*l) j
  · intro i hi hil
    rw [←pow_mul,coeff_mul_X_pow']
    rcases lt_or_gt_of_ne hil with h|h
    · have h₁ : s*i+s≤s*l := by simpa [Nat.mul_succ] using Nat.mul_le_mul_left s (Nat.succ_le_of_lt h)
      rw [if_pos (show s*i≤s*l+j by omega)]
      exact coeff_eq_zero_of_natDegree_lt (by have := hd i h; omega)
    · have h₁ : s*l+s≤s*i := by simpa [Nat.mul_succ] using Nat.mul_le_mul_left s (Nat.succ_le_of_lt h)
      simp [show ¬s*i≤s*l+j by omega]
  · simp

end
end RefinedBMV.AllNCubic.Interior
