import BoxJetInputRows
import BoxRowStages
import BoxTileEval

namespace RefinedBMV.AllNCubic.Interior
open Polynomial Finset
noncomputable section

/-- A packed factor plane and a bound on its complete absolute mass. These
are identical inputs for the signed, majorant, and three scalar products. -/
structure BoxPackedTable (T : BoxIntegerTable) (kb lb d stride w : ℕ) where
  rows : Array ℤ
  mass : ℤ
  linked : ∀ i ≤ kb, rows[i]?.getD 0 =
    boxOuterEval stride ((1 <<< w:ℕ):ℤ) (boxIntegerOuter d lb T i)
  bounded : (∑ i ∈ range (kb+1), ∑ l ∈ range (lb+1), ∑ j ∈ range (d+1), |T i l j|) ≤ mass

private theorem input_mass {T kb lb d stride w} (A : BoxPackedTable T kb lb d stride w) :
    (∑ i ∈ range (kb+1), boxMassPoly (boxFlatten stride (boxIntegerOuter d lb T i))) ≤ A.mass :=
  (sum_le_sum (fun i _ => box_integer_outer_mass stride d lb T i)).trans A.bounded

private theorem product_mass {a b kb lb d stride w} (A : BoxPackedTable a kb lb d stride w)
    (B : BoxPackedTable b kb lb d stride w) (k : ℕ) (hk : k≤kb) :
    boxMassPoly (boxFlatten stride (boxLineTriple (boxIntegerOuter d lb a) (boxIntegerOuter d lb b) k)) ≤
      A.mass^2*B.mass := by
  let f := evalRingHom (X^stride : Polynomial ℤ)
  change boxMassPoly (f _) ≤ _
  simp only [boxLineTriple,box_line_map]
  have H := box_mass_triple_total (fun i => f (boxIntegerOuter d lb a i))
    (fun i => f (boxIntegerOuter d lb b i)) kb k hk
  apply H.trans
  have nn (t : BoxIntegerTable) :
      0 ≤ ∑ i ∈ range (kb+1), boxMassPoly (f (boxIntegerOuter d lb t i)) := sum_nonneg fun _ _ => box_mass_nonneg _
  exact mul_le_mul (pow_le_pow_left₀ (nn a) (input_mass A) 2) (input_mass B) (nn b) (sq_nonneg _)

private theorem input_degree (d lb : ℕ) (t : BoxIntegerTable) (k : ℕ) :
    boxDegreeBound d (boxIntegerOuter d lb t k) := by
  intro l
  rw [boxIntegerOuter,box_column_coeff]
  split
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj; simp [box_int_prefix_coeff,not_le.mpr hj]
  · simp

private theorem product_degree (a b : BoxIntegerTable) (lb d k : ℕ) :
    boxDegreeBound (d+d+d) (boxLineTriple (boxIntegerOuter d lb a) (boxIntegerOuter d lb b) k) :=
  box_degree_line (fun i _ => box_degree_line (fun j _ => input_degree d lb a j) (fun j _ => input_degree d lb a j))
    (fun i _ => input_degree d lb b i)

private theorem word_mod {a b kb lb d stride w} (A : BoxPackedTable a kb lb d stride w)
    (B : BoxPackedTable b kb lb d stride w) (sq : Array ℤ) (m : ℤ) (k : ℕ) (hk : k≤kb)
    (h : ∀ i≤k, sq[i]?.getD 0 ≡ boxSquareRow m A.rows i [ZMOD m]) :
    boxSecondRow m sq B.rows k ≡ boxOuterEval stride ((1 <<< w:ℕ):ℤ)
      (boxLineTriple (boxIntegerOuter d lb a) (boxIntegerOuter d lb b) k) [ZMOD m] :=
  (box_staged_rows_mod m A.rows sq B.rows k h).trans
    (box_jet_rows_product stride _ m _ _ _ _ k (fun i hi => A.linked i (hi.trans hk)) (fun i hi => B.linked i (hi.trans hk)))

theorem box_tile_product_digit {g h p q kb lb d stride w} (G : BoxPackedTable g kb lb d stride w)
    (H : BoxPackedTable h kb lb d stride w) (P : BoxPackedTable p kb lb d stride w)
    (Q : BoxPackedTable q kb lb d stride w) (sg sp : Array ℤ) (k l j : ℕ) (hk : k≤kb) (hl : l≤lb) (hj : j≤d)
    (hw : 0<w) (hs : d+d+d<stride) (safe : 2*(G.mass^2*H.mass+P.mass^2*Q.mass)<((1 <<< w:ℕ):ℤ))
    (signed : Bool) :
    let slots := stride*(lb+1)
    let m := ((1 <<< w:ℕ):ℤ)^slots
    (∀ i≤k, sg[i]?.getD 0 ≡ boxSquareRow m G.rows i [ZMOD m]) →
    (∀ i≤k, sp[i]?.getD 0 ≡ boxSquareRow m P.rows i [ZMOD m]) →
    boxLane w slots (stride*l+j) (boxStageF1 m sg H.rows sp Q.rows k signed) =
      if signed then boxJetTriple g h k l j-boxJetTriple p q k l j else boxJetTriple g h k l j+boxJetTriple p q k l j := by
  dsimp only
  intro hg hp
  let a := boxLineTriple (boxIntegerOuter d lb g) (boxIntegerOuter d lb h) k
  let b := boxLineTriple (boxIntegerOuter d lb p) (boxIntegerOuter d lb q) k
  have A := word_mod G H sg _ k hk hg
  have B := word_mod P Q sp _ k hk hp
  have da := product_degree g h lb d k
  have db := product_degree p q lb d k
  have ma := product_mass G H k hk
  have mb := product_mass P Q k hk
  have hidx : stride*l+j < stride*(lb+1) := by
    calc
      stride*l+j < stride*l+stride := Nat.add_lt_add_left (by omega) _
      _ = stride*(l+1) := (Nat.mul_succ stride l).symm
      _ ≤ stride*(lb+1) := Nat.mul_le_mul_left stride (Nat.succ_le_succ hl)
  let m : ℤ := ((1 <<< w:ℕ):ℤ)^(stride*(lb+1))
  have ca := box_outer_triple_matches (box_integer_outer_matches d lb k l g hl)
    (box_integer_outer_matches d lb k l h hl) k (le_refl _) l (le_refl _) j hj
  have cb := box_outer_triple_matches (box_integer_outer_matches d lb k l p hl)
    (box_integer_outer_matches d lb k l q hl) k (le_refl _) l (le_refl _) j hj
  cases signed
  · have md : ∀ i, ((a+b).coeff i).natDegree<stride := fun i => by
      rw [coeff_add]; exact ((natDegree_add_le ..).trans (max_le (da i) (db i))).trans_lt hs
    have mass : 2*boxMassPoly (boxFlatten stride (a+b)) < ((1 <<< w:ℕ):ℤ) := by
      unfold boxFlatten; rw [eval_add]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((box_mass_add ..).trans (add_le_add ma mb)) (by norm_num)) safe
    have z := box_signed_outer_digit (a+b) (boxSecondRow m sg H.rows k+boxSecondRow m sp Q.rows k) w stride (stride*(lb+1)) l j hw (by omega) hidx md mass
      (by rw [map_add]; exact A.add B)
    simpa only [boxStageF1,Bool.false_eq_true,ite_false,coeff_add,a,b,ca,cb] using z
  · have md : ∀ i, ((a-b).coeff i).natDegree<stride := fun i => by
      rw [coeff_sub]; exact ((natDegree_sub_le ..).trans (max_le (da i) (db i))).trans_lt hs
    have mass : 2*boxMassPoly (boxFlatten stride (a-b)) < ((1 <<< w:ℕ):ℤ) := by
      unfold boxFlatten; rw [eval_sub]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((box_mass_sub ..).trans (add_le_add ma mb)) (by norm_num)) safe
    have z := box_signed_outer_digit (a-b) (boxSecondRow m sg H.rows k-boxSecondRow m sp Q.rows k) w stride (stride*(lb+1)) l j hw (by omega) hidx md mass
      (by rw [map_sub]; exact A.sub B)
    simpa only [boxStageF1,ite_true,coeff_sub,a,b,ca,cb] using z

end
end RefinedBMV.AllNCubic.Interior
