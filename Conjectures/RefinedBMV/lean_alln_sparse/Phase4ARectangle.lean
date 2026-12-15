import Phase4AAccountSound
import Phase4AWordSound
import Phase4ARectangleSound

namespace RefinedBMV.AllNCubic.Interior
open Finset Phase4ARatio
noncomputable section

private abbrev count := phase4aCount
private abbrev W := phase4aOrigWord
private abbrev C (w : Nat) := w >>> 36
private abbrev S : ℝ := 2^96

private theorem indexSmall : ∀ j : Fin 11, phase4aAnchorIndex j.val < count := by decide +kernel
private def ix (j : Fin 11) : Fin count := ⟨phase4aAnchorIndex j.val,indexSmall j⟩
private def anchors : Fin 11 ↪ Fin count :=
  ⟨ix, by
    have uniq : ∀ a b : Fin 11, phase4aAnchorIndex a.val = phase4aAnchorIndex b.val → a=b := by decide +kernel
    exact fun a b h => uniq a b (congrArg Fin.val h)⟩

private theorem anchorFacts : ∀ a : Fin 11,
    phase4aNegative (ix a).val = false ∧ W (ix a).val = phase4aAnchorWord a.val ∧
    (phase4aAnchorWord a.val >>> 35) % 2 = 0 ∧ phase4aWordDigit (phase4aAnchorWord a.val) 6 = 0 := by
  decide +kernel

private theorem weight_pos {w : Nat} (h : (w >>> 35) % 2 = 0) (e : ℝ) :
    (phase4aDecode w).weight e = (C w:ℝ)*e^phase4aWordDigit w 6 := by
  simp [phase4aDecode,phase4aWordDigit,C,h,← Int.natCast_shiftRight]

private theorem weight_neg {w : Nat} (h : (w >>> 35) % 2 = 1) (e : ℝ) :
    -(phase4aDecode w).weight e = (C w:ℝ)*e^phase4aWordDigit w 6 := by
  simp [phase4aDecode,phase4aWordDigit,C,h,← Int.natCast_shiftRight]

private theorem same_eq {x y : NumericAxis} (h : phase4aSameAxis x y = true) : x=y := by
  cases x; cases y
  simpa [phase4aSameAxis,and_assoc] using h

private theorem compared {w : Witness} {k s : Nat} {a p : Axis}
    (hv : w.valid = true) (hm : phase4aWitnessMatches w k s (encode a) (encode p) = true) :
    AxisComparison k a p s (1/22) (((w.numerator:ℚ)/2^96:ℚ):ℝ) := by
  simp only [phase4aWitnessMatches,Bool.and_eq_true,beq_iff_eq] at hm
  obtain ⟨⟨⟨hk,hs⟩,ha⟩,hp⟩ := hm
  apply Phase4ARatio.sound (useRaised := w.useRaised)
  simpa only [Witness.valid,hk,hs,same_eq ha,same_eq hp] using hv

private theorem low_real (a : Axis) (s : Nat) (h : 0 ≤ lo (encode a) s) :
    0 ≤ a.base s - (1/22:ℝ)*((a.step:ℝ)+a.degree) := by
  have hx : ((lo (encode a) s : ℚ) : ℝ) = a.base s - (1/22:ℝ)*((a.step:ℝ)+a.degree) := by
    norm_num [lo,base,encode,Axis.base]
  rw [← hx]
  exact_mod_cast h

private def betaW (i : Fin count) := rectWitness (phase4aBetaId i.val)
private def gapW (i : Fin count) := rectWitness (phase4aGapId i.val)
private def rounded (w : Witness) : ℝ := ((w.numerator:ℚ)/2^96:ℚ)
private def charge (i : Fin count) : ℝ := (phase4aDebit i.val:ℝ)/S

private theorem debit_weight {c b q d a t : Nat} (h : c*b*q ≤ d*a*22^t*2^96)
    {e : ℝ} (he : InRange 22 e) :
    (c:ℝ)*e^t*((b:ℝ)/S)*((q:ℝ)/S) ≤ (d:ℝ)/S*a := by
  have ep := pow_le_pow_left₀ he.1.le he.2 t
  have hi : (c:ℝ)*b*q ≤ (d:ℝ)*a*22^t*S := by unfold S; exact_mod_cast h
  calc
    _ ≤ (c:ℝ)*(1/22:ℝ)^t*((b:ℝ)/S)*((q:ℝ)/S) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ep
        (Nat.cast_nonneg c)) (by positivity)) (by positivity)
    _ = ((c:ℝ)*b*q)/(22^t*S^2) := by rw [div_pow,one_pow]; ring
    _ ≤ ((d:ℝ)*a*22^t*S)/(22^t*S^2) := div_le_div_of_nonneg_right hi (by positivity)
    _ = _ := by field_simp <;> ring

theorem phase4a_rectangle_coeff (verified : Phase4ACheckedReceipts) (words : Phase4ACheckedWords)
    (e : ℝ) (he : InRange 22 e) (K : ℕ) (hK : 392 ≤ K)
    (L : ℕ) (hL : 53 ≤ L) : 0 ≤ coeff univ phase4aTerm 20 4 K L e := by
  refine phase4a_rectangle_from_receipts phase4aTerm anchors phase4aNegSet phase4aAssign
    (fun i => rounded (betaW i)) (fun i => rounded (gapW i)) charge ?_ ?_ ?_ ?_ e he K hK L hL
  · intro a h
    exact Bool.false_ne_true ((anchorFacts a).1.symm.trans (mem_filter.mp h).2)
  · intro i hi
    let owner := phase4aAssign i
    let aw := phase4aAnchorWord owner.val
    have o : phase4aOwner i.val = owner.val := (phase4a_owner_val verified hi).symm
    have h := phase4a_record_checked verified i
    simp only [phase4aRecordOK,(mem_filter.mp hi).2,ite_true,decide_eq_true_eq,o] at h
    obtain ⟨_,hneg,hb,hq,hw⟩ := h
    have ia : anchors owner = ix owner := rfl
    simp only [phase4a_term_word words]
    rw [show phase4aOrigWord (anchors (phase4aAssign i)).val = phase4aAnchorWord owner.val from
      (anchorFacts owner).2.1]
    refine ⟨compared (rectWitness_valid _) hb,compared (rectWitness_valid _) hq,?_,?_,?_⟩
    · unfold rounded; positivity
    · unfold rounded; positivity
    · intro x hx
      rw [weight_neg hneg,weight_pos (anchorFacts owner).2.2.1,(anchorFacts owner).2.2.2,pow_zero,mul_one]
      refine ⟨mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1.le _),?_⟩
      simpa [rounded,betaW,gapW,charge] using debit_weight hw hx
  · intro a
    change (∑ i ∈ phase4aNegSet.filter (fun i => phase4aAssign i = a), (phase4aDebit i.val:ℝ)/S) < 1
    rw [← sum_div,div_lt_iff₀ (by positivity : 0 < S),one_mul,← Nat.cast_sum]
    change (phase4aSpent a:ℝ) < _
    rw [phase4a_spent_exact verified]
    have small : ∀ j : Fin 11, phase4aAnchorTotal j.val < 2^96 := by decide +kernel
    unfold S; exact_mod_cast small a
  · intro i hi
    have hn : phase4aNegative i.val ≠ true := fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    have h := phase4a_record_checked verified i
    have hfalse : phase4aNegative i.val = false := by cases v : phase4aNegative i.val <;> simp_all
    simp only [phase4aRecordOK,hfalse,Bool.false_eq_true,ite_false,decide_eq_true_eq] at h
    rw [phase4a_term_word words]
    refine ⟨low_real _ _ h.2.1,low_real _ _ h.2.2,?_⟩
    intro x hx
    rw [weight_pos h.1]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1.le _)

end
end RefinedBMV.AllNCubic.Interior
