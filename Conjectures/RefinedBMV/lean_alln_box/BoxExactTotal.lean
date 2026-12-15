import BoxLeadingEval

namespace RefinedBMV.AllNCubic.Interior
open Polynomial Finset
noncomputable section

def boxTotalRaw (s : List BoxAtom) (kb lb d k : ℕ) : ℤ :=
  ∑ i ∈ range (k+1), boxBoundRaw s kb lb i d

private theorem total_upper (s : List BoxAtom) (kb lb d k stride : ℕ) :
    (∑ i ∈ range (k+1), boxMassPoly (boxFlatten stride (boxOuterInput s kb lb d i))) ≤
    boxTotalRaw s kb lb d k := by
  apply sum_le_sum; intro i _
  rw [box_flat_input]
  exact box_source_poly_mass s stride kb lb i d _

private theorem triple_upper (s t : List BoxAtom) (kb lb d k stride : ℕ) :
    boxMassPoly (boxFlatten stride (boxLineTriple (boxOuterInput s kb lb d) (boxOuterInput t kb lb d) k)) ≤
      (boxTotalRaw s kb lb d k)^2*boxTotalRaw t kb lb d k := by
  let f := evalRingHom (X^stride : Polynomial ℤ)
  change boxMassPoly (f _) ≤ _
  simp only [boxLineTriple,box_line_map]
  have H := box_mass_triple_total (fun i => f (boxOuterInput s kb lb d i))
    (fun i => f (boxOuterInput t kb lb d i)) k k (le_refl _)
  apply H.trans
  have nn (a : List BoxAtom) :
      0 ≤ ∑ i ∈ range (k+1), boxMassPoly (f (boxOuterInput a kb lb d i)) := sum_nonneg fun _ _ => box_mass_nonneg _
  apply mul_le_mul _ (total_upper t kb lb d k stride) (nn t) (sq_nonneg _)
  exact pow_le_pow_left₀ (nn s) (total_upper s kb lb d k stride) 2

theorem box_total_raw_bounds (kb lb d k stride : ℕ) :
    boxMassPoly (boxFlatten stride (boxFullOuter kb lb d k)) ≤
      (boxTotalRaw boxInputG kb lb d k)^2*boxTotalRaw boxInputH kb lb d k +
      (boxTotalRaw boxInputP kb lb d k)^2*boxTotalRaw boxInputQ kb lb d k := by
  rw [boxFullOuter,boxFlatten,eval_sub]
  exact (box_mass_sub ..).trans (add_le_add (triple_upper boxInputG boxInputH kb lb d k stride)
    (triple_upper boxInputP boxInputQ kb lb d k stride))

theorem box_locally_bounded_digit (p : BoxOuter) (z : ℤ) (w stride slots l j : ℕ)
    (hw : 0<w) (hj : j<stride) (hi : stride*l+j<slots)
    (hd : ∀ i<l, (p.coeff i).natDegree<stride)
    (hb : 2*boxMassPoly (boxFlatten stride p)<((1 <<< w:ℕ):ℤ))
    (hz : z ≡ boxOuterEval stride ((1 <<< w:ℕ):ℤ) p [ZMOD ((1 <<< w:ℕ):ℤ)^slots]) :
    boxLane w slots (stride*l+j) z = (p.coeff l).coeff j := by
  let b : ℤ := (1 <<< w:ℕ)
  let f := boxFlatten stride p
  have bp : 0 < b := by
    change (0:ℤ) < ((1 <<< w:ℕ):ℤ)
    exact_mod_cast (show 0 < (1 <<< w:ℕ) by simp [Nat.shiftLeft_eq])
  have hv : z ≡ f.eval b [ZMOD b^(stride*l+j+1)] := by
    apply hz.of_dvd
    use b^(slots-(stride*l+j+1))
    rw [←pow_add]; congr 1; omega
  rw [box_lane_eq_digit _ _ _ hw hi,box_packed_digit_modEq b (b/2) bp _ _ _ hv]
  refine (box_packed_digit f b (b/2) bp _ ?_).trans (box_flat_coeff_local p stride l j hj hd)
  intro i _
  have H : |f.coeff i| ≤ boxMassPoly f := by
    by_cases h : i≤f.natDegree
    · exact single_le_sum (f := fun t => |f.coeff t|) (fun t _ => abs_nonneg _) (mem_range.mpr (by omega))
    · simp [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h),box_mass_nonneg]
  change 2*boxMassPoly f < b at hb
  have H' := abs_le.mp H
  omega

end
end RefinedBMV.AllNCubic.Interior
