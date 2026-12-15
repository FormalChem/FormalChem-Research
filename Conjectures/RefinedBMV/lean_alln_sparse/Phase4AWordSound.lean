import Phase4ATerms
import Phase4AZeroCheck

namespace RefinedBMV.AllNCubic.Interior
noncomputable section

private theorem decoded_group {w : Nat} {x : Phase4AGroup × Phase4AAtom}
    (h : phase4aMatchesGroup w x = true) : phase4aDecode w = x.1.term x.2 := by
  obtain ⟨hm,hr,hu,hv,hy,hz,he,hc⟩ := of_decide_eq_true h
  change (⟨⟨-(phase4aWordDigit w 0:Int),phase4aWordDigit w 2,phase4aWordDigit w 4⟩,
      ⟨-(phase4aWordDigit w 1:Int),phase4aWordDigit w 3,phase4aWordDigit w 5⟩,
      fun e => (phase4aSignedCoefficient w:ℝ)*e^phase4aWordDigit w 6⟩ : Term) = _
  simp only [hm,hr,hu,hv,hy,hz,he,hc,Nat.cast_zero,neg_zero,Phase4AGroup.term]

abbrev Phase4ACheckedWords := Phase4AGroupWindow 0 10459 phase4aGroups

private theorem lookup_congr {xs ys : List (Phase4AGroup × Phase4AAtom)} (h : xs = ys)
    (i : Nat) (hx : i < xs.length) (hy : i < ys.length) :
    (xs[i]).1.term (xs[i]).2 = (ys[i]).1.term (ys[i]).2 := by subst ys; rfl

private theorem zeroTerm_get (flag : Bool) {n : Nat} (eq : n = (phase4aZeroSector flag).length)
    (i : Fin n) (hi : i.val < (phase4aZeroSector flag).length) :
    ((phase4aZeroSector flag)[i.val]).1.term ((phase4aZeroSector flag)[i.val]).2 =
    phase4aZeroTerm flag (i.cast eq) := rfl

set_option maxRecDepth 25000 in
private theorem raw_decodes (verified : Phase4ACheckedWords) (i : Fin 10459) :
    phase4aDecode (phase4aZeroWord i.val) =
    phase4aZeroTerm false (i.cast phase4aZeroSize_false.symm) := by
  have hi : i.val < (phase4aGroupRaw phase4aGroups).length := by
    rw [verified.size]; exact i.isLt
  have h := phase4aCheckGroup_at verified.valid i.val hi
  rw [Nat.zero_add] at h
  have hd := decoded_group (w := phase4aZeroWord i.val)
    (x := (phase4aGroupRaw phase4aGroups)[i.val]'hi) h
  have hy : i.val < (phase4aZeroSector false).length := by rw [phase4aZeroSize_false]; exact i.isLt
  have hs : phase4aGroupRaw phase4aGroups = phase4aZeroSector false := by
    simp only [phase4aZeroSector,phase4aGroupRaw,Bool.false_eq_true,ite_false]
  have mid := @lookup_congr (phase4aGroupRaw phase4aGroups) (phase4aZeroSector false) hs i.val hi hy
  have right := zeroTerm_get false phase4aZeroSize_false.symm i hy
  exact hd.trans (mid.trans right)

theorem phase4a_term_word (verified : Phase4ACheckedWords) (i : Fin phase4aCount) :
    phase4aTerm i = phase4aDecode (phase4aOrigWord i.val) := by
  change (fun j : Fin (139273+10459) => phase4aTerm j = phase4aDecode (phase4aOrigWord j.val)) i
  apply Fin.addCases (motive := fun j : Fin (139273+10459) =>
    phase4aTerm j = phase4aDecode (phase4aOrigWord j.val)) _ _ i
  · intro j
    simp [phase4aTerm,Fin.addCases_left,phase4aCommon,phase4aOrigWord,j.isLt]
  · intro j
    simpa [phase4aTerm,Fin.addCases_right,phase4aOrigWord] using (raw_decodes verified j).symm

end
end RefinedBMV.AllNCubic.Interior
