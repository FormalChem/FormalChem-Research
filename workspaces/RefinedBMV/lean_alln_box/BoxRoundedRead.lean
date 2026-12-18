import BoxRoundedNormData
import BoxRoundColumns
import BoxBlockSound
import BoxJetInputRows

namespace RefinedBMV.AllNCubic.Interior
open Finset Polynomial

theorem box_horner_lane (w stride cap d : ℕ) (f : ℕ → ℕ → ℤ)
    (hw : 0<w) (hs : d<stride)
    (bounds : ∀ l≤cap, ∀ j≤d, let b : ℤ := (1 <<< w:ℕ)
      0≤f l j+b/2 ∧ f l j+b/2<b)
    (l j : ℕ) (hl : l≤cap) (hj : j≤d) :
    let b : ℤ := (1 <<< w:ℕ)
    boxLane w (stride*(cap+1)) (stride*l+j)
      (boxHorner (b^stride) (cap+1) (fun i => boxHorner b (d+1) (f i))) = f l j := by
  let b : ℤ := (1 <<< w:ℕ)
  let p := boxPackQ stride cap (fun i => boxIntPrefix d (f i))
  have hb : 0<b := by
    change (0:ℤ)<((1 <<< w:ℕ):ℤ)
    exact_mod_cast (show 0<(1 <<< w:ℕ) by simp [Nat.shiftLeft_eq])
  have he : p.eval b=boxHorner (b^stride) (cap+1) (fun i => boxHorner b (d+1) (f i)) := by
    simp [p,boxPackQ,boxIntPrefix,eval_finsetSum,box_horner_sum,pow_mul]
  have entry (x y : ℕ) (hx : x≤cap) (hy : y<stride) :
      p.coeff (stride*x+y)=if y≤d then f x y else 0 := by
    apply (box_pack_q_coeff _ _ _ _ hx hy _ ?_).trans (box_int_prefix_coeff ..)
    intro i _
    apply lt_of_le_of_lt _ hs
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro v hv; simp [box_int_prefix_coeff,not_le.mpr hv]
  have hpos : stride*l+j<stride*(cap+1) := by
    have le := Nat.mul_le_mul_left stride (Nat.succ_le_succ hl)
    simp only [Nat.mul_succ] at le ⊢; omega
  have safe (i : ℕ) (hi : i≤stride*l+j) : 0≤p.coeff i+b/2 ∧ p.coeff i+b/2<b := by
    have hdiv : i/stride<l+1 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by
      rw [Nat.succ_mul,Nat.mul_comm l stride]; omega)
    have hmod := Nat.mod_lt i (show 0<stride by omega)
    have H := entry (i/stride) (i%stride) (by omega) hmod
    rw [Nat.div_add_mod] at H
    rw [H]
    split
    · exact bounds _ (by omega) _ (by assumption)
    · simp only [zero_add];omega
  change boxLane w _ _ (boxHorner (b^stride) _ _)=_
  rw [←he,box_lane_eq_digit _ _ _ hw hpos,box_packed_digit p b (b/2) hb _ safe,
      entry _ _ hl (by omega),if_pos hj]

private theorem digit_bound (c : BoxSeedLayout) (a : ℤ) (j : ℕ) :
    |boxBlockDigit c.sourceWidth j a|≤c.sourceBase := by
  have pos : 0<c.sourceBase := by
    change (0:ℤ)<((1 <<< c.sourceWidth:ℕ):ℤ)
    exact_mod_cast (show 0<(1 <<< c.sourceWidth:ℕ) by simp [Nat.shiftLeft_eq])
  let x := a/((1 <<< (c.sourceWidth*j):ℕ):ℤ)
  have h0 := Int.emod_nonneg x pos.ne'
  have h1 := Int.emod_lt_of_pos x pos
  change |x%c.sourceBase-c.sourceBase/2|≤c.sourceBase
  rw [abs_le]; constructor <;> omega

private theorem round_bound (c : BoxSeedLayout) (k l j : ℕ) (hl : l≤c.qCap) (v : ℤ)
    (hv : |v|≤c.sourceBase) (safe : c.roundFits k) :
    let b : ℤ := (1 <<< c.jetWidth:ℕ)
    0≤c.round v k l j+b/2 ∧ c.round v k l j+b/2<b := by
  let b : ℤ := (1 <<< c.jetWidth:ℕ)
  let n : ℤ := ((2^c.precision*c.betaCap^k*c.qCap^l:ℕ):ℤ)
  let den := boxSeedDen c.betaCap c.qCap k l j
  let den0 := boxSeedDen c.betaCap c.qCap k l 0
  have hb : 0<b := by
    change (0:ℤ)<((1 <<< c.jetWidth:ℕ):ℤ)
    exact_mod_cast (show 0<(1 <<< c.jetWidth:ℕ) by simp [Nat.shiftLeft_eq])
  have hn : 0≤n := Int.natCast_nonneg _
  have hd : 0<(den:ℤ) := by dsimp [den,boxSeedDen]; positivity
  have hden : den0≤den := by
    dsimp [den,den0,boxSeedDen]
    simp only [pow_zero,mul_one]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have bound : c.sourceBase*n < b/2*(den:ℤ) :=
    (safe ⟨l,by omega⟩).trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast hden) (by omega))
  obtain ⟨lo,hi⟩ := abs_le.mp hv
  have minv := mul_le_mul_of_nonneg_right lo hn
  have maxv := mul_le_mul_of_nonneg_right hi hn
  have left : -(b/2)≤v*n/(den:ℤ) := (Int.le_ediv_iff_mul_le hd).2 (by
    rw [neg_mul] at minv ⊢; omega)
  have right : v*n/(den:ℤ)<b/2 := (Int.ediv_lt_iff_lt_mul hd).2 (maxv.trans_lt bound)
  change 0≤v*n/(den:ℤ)+b/2 ∧ v*n/(den:ℤ)+b/2<b
  constructor <;> omega

theorem box_signed_rounded_lane (c : BoxSeedLayout) (raw : ℤ) (k l j : ℕ)
    (hw : 0<c.jetWidth) (hs : c.degree<c.jetStride) (safe : c.roundFits k)
    (hl : l≤c.qCap) (hj : j≤c.degree) :
    boxLane c.jetWidth (c.jetStride*(c.qCap+1)) (c.jetStride*l+j) (c.roundedWord raw k false) =
      c.round (boxBlockDigit c.sourceWidth j (c.sourceColumn raw l)) k l j := by
  let f := fun x y => c.round (boxBlockDigit c.sourceWidth y (c.sourceColumn raw x)) k x y
  exact box_horner_lane c.jetWidth c.jetStride c.qCap c.degree f hw hs
    (fun x hx y _ => round_bound c k x y hx _ (digit_bound ..) safe) l j hl hj

private theorem norm_lanes (w slots stride d l : ℕ) (word : ℤ) :
    boxRoundedNorm w slots stride d l word = ∑ j ∈ range (d+1), |boxLane w slots (stride*l+j) word| := by
  have H (f : ℕ → ℤ) (n : ℕ) : ((List.range n).map f).sum=∑ i ∈ range n,f i := by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ,ih,sum_range_succ]
  rw [boxRoundedNorm,H]
  apply sum_congr rfl;intro j hj
  exact congrArg abs (box_block_digit_eq_lane w slots (stride*l) d j (Nat.le_of_lt_succ (mem_range.mp hj)) word)

theorem box_norm_from_checked_word (c : BoxSeedLayout) (raw word : ℤ) (k w : ℕ) (δ : BoxScalarTable)
    (hw : 0<c.jetWidth) (hs : c.degree<c.jetStride) (safe : c.roundFits k)
    (checked : c.roundedWord raw k false=word) :
    c.normWord raw k w δ=boxHorner ((1 <<< w:ℕ):ℤ) (c.qCap+1) (fun l =>
      boxRoundedNorm c.jetWidth (c.jetStride*(c.qCap+1)) c.jetStride c.degree l word+(c.degree+1:ℕ)*δ k l) := by
  rw [box_norm_as_columns,←checked]
  apply box_horner_congr; intro l hl
  rw [norm_lanes]
  apply congrArg (fun z : ℤ => z+(c.degree+1:ℕ)*δ k l)
  apply sum_congr rfl;intro j hj
  rw [box_signed_rounded_lane c raw k l j hw hs safe (by omega) (Nat.le_of_lt_succ (mem_range.mp hj))] <;> rfl

theorem box_norm_with_columns (c : BoxSeedLayout) (raw word : ℤ) (k w : ℕ) (δ : BoxScalarTable)
    (v : ℕ → ℤ) (hw : 0<c.jetWidth) (hs : c.degree<c.jetStride) (safe : c.roundFits k)
    (checked : c.roundedWord raw k false=word)
    (norms : ∀ l, l<c.qCap+1 → boxRoundedNorm c.jetWidth (c.jetStride*(c.qCap+1)) c.jetStride c.degree l word=v l) :
    c.normWord raw k w δ=boxHorner ((1 <<< w:ℕ):ℤ) (c.qCap+1) (fun l => v l+(c.degree+1:ℕ)*δ k l) := by
  rw [box_norm_from_checked_word c raw word k w δ hw hs safe checked]
  apply box_horner_congr; intro i hi
  rw [norms i hi]

end RefinedBMV.AllNCubic.Interior
