import BoxIntegerPlane
import BoxLineMass
import BoxLane

namespace RefinedBMV.AllNCubic.Interior
open Polynomial Finset
noncomputable section

def boxIntegerOuter (d lmax : ℕ) (t : BoxIntegerTable) (k : ℕ) : BoxOuter :=
  boxColumnPoly lmax fun l => boxIntPrefix d (t k l)

def BoxOuterMatches (p : ℕ → BoxOuter) (a : BoxIntegerTable) (k l d : ℕ) :=
  ∀ i ≤ k, ∀ j ≤ l, ∀ m ≤ d, ((p i).coeff j).coeff m = a i j m

theorem box_integer_outer_matches (d lmax k l : ℕ) (t : BoxIntegerTable) (hl : l≤lmax) :
    BoxOuterMatches (boxIntegerOuter d lmax t) t k l d := by
  intro i _ j hj m hm
  simp [boxIntegerOuter,box_column_coeff,box_int_prefix_coeff,hj.trans hl,hm]

private theorem line_matches {p q : ℕ → BoxOuter} {a b : BoxIntegerTable} {k l d : ℕ}
    (hp : BoxOuterMatches p a k l d) (hq : BoxOuterMatches q b k l d) :
    BoxOuterMatches (boxLine p q) (boxJetProduct a b) k l d := by
  intro i hi j hj m hm
  simp only [box_outer_line_coeff,finsetSum_coeff,boxJetProduct,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl; intro x hx
  apply sum_congr rfl; intro y hy
  apply sum_congr rfl; intro z hz
  rw [hp _ ((Nat.le_of_lt_succ (mem_range.mp hx)).trans hi) _ ((Nat.le_of_lt_succ (mem_range.mp hy)).trans hj)
      _ ((Nat.le_of_lt_succ (mem_range.mp hz)).trans hm),
    hq _ ((Nat.sub_le ..).trans hi) _ ((Nat.sub_le ..).trans hj) _ ((Nat.sub_le ..).trans hm)]

theorem box_outer_triple_matches {p q : ℕ → BoxOuter} {a b : BoxIntegerTable} {k l d : ℕ}
    (hp : BoxOuterMatches p a k l d) (hq : BoxOuterMatches q b k l d) :
    BoxOuterMatches (boxLineTriple p q) (boxJetTriple a b) k l d := line_matches (line_matches hp hp) hq

def boxOuterEval (stride : ℕ) (b : ℤ) : BoxOuter →+* ℤ :=
  (Polynomial.evalRingHom b).comp (Polynomial.evalRingHom (X^stride))

private theorem int_cauchy_eq (a b : ℕ → ℤ) (k : ℕ) : boxIntCauchy a b k = boxLine a b k := by
  have eqn (n : ℕ) (f : ℕ → ℤ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ,ih,sum_range_succ]
  exact eqn _ _

theorem box_jet_rows_product (stride : ℕ) (b m : ℤ) (g h : Array ℤ) (p q : ℕ → BoxOuter) (k : ℕ)
    (hg : ∀ i ≤ k, g[i]?.getD 0 = boxOuterEval stride b (p i))
    (hh : ∀ i ≤ k, h[i]?.getD 0 = boxOuterEval stride b (q i)) :
    boxRowTriple m g h k ≡ boxOuterEval stride b (boxLineTriple p q k) [ZMOD m] := by
  have H := box_row_triple_sound m g h (fun i => boxOuterEval stride b (p i))
    (fun i => boxOuterEval stride b (q i)) k (fun i hi => by rw [hg i hi]) (fun i hi => by rw [hh i hi])
  have eqn (a b : ℕ → ℤ) : boxIntCauchy a b = boxLine a b := funext (int_cauchy_eq a b)
  simpa only [eqn,boxLineTriple,box_line_map] using H

theorem box_signed_outer_digit (p : BoxOuter) (z : ℤ) (w stride slots l j : ℕ)
    (hw : 0<w) (hj : j<stride) (hi : stride*l+j<slots)
    (hd : ∀ i, (p.coeff i).natDegree<stride)
    (hb : 2*boxMassPoly (boxFlatten stride p) < ((1 <<< w:ℕ):ℤ))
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
  refine (box_packed_digit f b (b/2) bp _ ?_).trans (box_flat_coeff p stride l j hj hd)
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
