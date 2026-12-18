import BoxOuter
import BoxRawEval

namespace RefinedBMV.AllNCubic.Interior
open Polynomial Finset
noncomputable section

def boxFlatten (stride : ℕ) (p : BoxOuter) := p.eval (X^stride)

theorem box_flat_coeff (p : BoxOuter) (stride l j : ℕ) (hj : j < stride)
    (hd : ∀ i, (p.coeff i).natDegree < stride) :
    (boxFlatten stride p).coeff (stride*l+j) = (p.coeff l).coeff j := by
  let n := max l p.natDegree
  have he : boxFlatten stride p = boxPackQ stride n p.coeff := by
    rw [boxFlatten,eval_eq_sum_range' (Nat.lt_succ_of_le (le_max_right l p.natDegree)),boxPackQ]
    simp only [pow_mul,n]
  rw [he]
  exact box_pack_q_coeff stride n l j (le_max_left ..) hj _ fun i _ => hd i

def boxDegreeBound (n : ℕ) (p : BoxOuter) := ∀ i, (p.coeff i).natDegree ≤ n

theorem box_degree_mul {a b : BoxOuter} {m n : ℕ} (ha : boxDegreeBound m a) (hb : boxDegreeBound n b) :
    boxDegreeBound (m+n) (a*b) := by
  intro i
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le; intro j _
  exact (natDegree_mul_le ..).trans (Nat.add_le_add (ha _) (hb _))

theorem box_degree_line {a b : ℕ → BoxOuter} {m n k : ℕ}
    (ha : ∀ i ≤ k, boxDegreeBound m (a i)) (hb : ∀ i ≤ k, boxDegreeBound n (b i)) :
    boxDegreeBound (m+n) (boxLine a b k) := by
  intro l
  rw [boxLine,finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le; intro i hi
  exact box_degree_mul (ha _ (by simpa using hi)) (hb _ (Nat.sub_le ..)) l

theorem box_outer_degree (s : List BoxAtom) (kb lb d k h : ℕ) (hs : ∀ a ∈ s, a.epsDegree ≤ h) :
    boxDegreeBound (2*d+h) (boxOuterInput s kb lb d k) := by
  intro l
  rw [boxOuterInput,box_column_coeff]
  split
  · induction s with
    | nil => simp [boxPlaneInt]
    | cons a v ih =>
      apply (natDegree_add_le ..).trans
      exact max_le ((box_int_plane_degree ..).trans (Nat.add_le_add_left (hs a (by simp)) _))
        (ih (fun z hz => hs z (by simp [hz])))
  · simp

theorem box_flat_input (s : List BoxAtom) (kb lb d k stride : ℕ) :
    boxFlatten stride (boxOuterInput s kb lb d k) =
      (s.map (fun a => boxPackQ stride lb (a.intPlane kb lb k d))).sum := by
  simp only [boxFlatten,boxOuterInput,boxColumnPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,← pow_mul]
  induction s with
  | nil => simp [boxPlaneInt]
  | cons a t ih =>
    simpa only [boxPlaneInt,List.map_cons,List.sum_cons,add_mul,sum_add_distrib,boxPackQ] using
      congrArg ((boxPackQ stride lb (a.intPlane kb lb k d)) + ·) ih

def boxMassPoly (p : Polynomial ℤ) := ∑ i ∈ range (p.natDegree+1), |p.coeff i|

private def envelope (p : Polynomial ℤ) := boxIntPrefix p.natDegree (fun i => |p.coeff i|)

private theorem envelope_covers (p : Polynomial ℤ) : BoxMajorizes (envelope p) p := by
  intro i
  rw [envelope,box_int_prefix_coeff]
  by_cases hi : i ≤ p.natDegree
  · simp [hi]
  · simp [hi,coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi)]

private theorem envelope_mass (p : Polynomial ℤ) : (envelope p).eval 1 = boxMassPoly p := by
  simp [envelope,boxIntPrefix,boxMassPoly,eval_finsetSum]

theorem box_mass_nonneg (p : Polynomial ℤ) : 0 ≤ boxMassPoly p := sum_nonneg fun i _ => abs_nonneg _

theorem box_mass_add (p q : Polynomial ℤ) : boxMassPoly (p+q) ≤ boxMassPoly p+boxMassPoly q := by
  exact (box_majorant_bounds_prefix_mass (box_majorizes_add (envelope_covers p) (envelope_covers q))
    (p+q).natDegree).trans_eq (by simp [envelope_mass])

theorem box_mass_sub (p q : Polynomial ℤ) : boxMassPoly (p-q) ≤ boxMassPoly p+boxMassPoly q := by
  exact (box_majorant_bounds_prefix_mass (box_majorizes_sub (envelope_covers p) (envelope_covers q))
    (p-q).natDegree).trans_eq (by simp [envelope_mass])

theorem box_mass_mul (p q : Polynomial ℤ) : boxMassPoly (p*q) ≤ boxMassPoly p*boxMassPoly q := by
  exact (box_majorant_bounds_prefix_mass (box_majorizes_mul (envelope_covers p) (envelope_covers q))
    (p*q).natDegree).trans_eq (by simp [envelope_mass])

private theorem mass_sum {ι : Type*} (v : Finset ι) (f : ι → Polynomial ℤ) :
    boxMassPoly (∑ i ∈ v, f i) ≤ ∑ i ∈ v, boxMassPoly (f i) := by
  classical
  induction v using Finset.induction_on with
  | empty => simp [boxMassPoly]
  | insert a v ha ih =>
    simp only [sum_insert ha]
    exact (box_mass_add ..).trans (add_le_add (le_refl _) ih)

theorem box_mass_line {a b : ℕ → Polynomial ℤ} {k : ℕ} {u v : ℤ} (hu : 0 ≤ u)
    (ha : ∀ i ≤ k, boxMassPoly (a i) ≤ u) (hb : ∀ i ≤ k, boxMassPoly (b i) ≤ v) :
    boxMassPoly (boxLine a b k) ≤ (k+1:ℕ)*u*v := by
  apply (mass_sum ..).trans
  calc
    _ ≤ ∑ _i ∈ range (k+1), u*v := sum_le_sum fun i hi =>
      (box_mass_mul ..).trans (mul_le_mul (ha _ (by simpa using hi)) (hb _ (Nat.sub_le ..)) (box_mass_nonneg _) hu)
    _ = _ := by simp [mul_assoc]

end
end RefinedBMV.AllNCubic.Interior
