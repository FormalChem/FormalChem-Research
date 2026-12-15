import Phase4ATerms
import Phase4AQZeroChecked

namespace RefinedBMV.AllNCubic.Interior
noncomputable section

private theorem decoded_group {w : Nat} {x : Phase4AGroup × Phase4AAtom}
    (h : phase4aMatchesGroup w x = true) : phase4aDecode w = x.1.term x.2 := by
  obtain ⟨hm,hr,hu,hv,hy,hz,he,hc⟩ := of_decide_eq_true h
  change (⟨⟨-(phase4aWordDigit w 0:Int),phase4aWordDigit w 2,phase4aWordDigit w 4⟩,
      ⟨-(phase4aWordDigit w 1:Int),phase4aWordDigit w 3,phase4aWordDigit w 5⟩,
      fun e => (phase4aSignedCoefficient w:ℝ)*e^phase4aWordDigit w 6⟩ : Term) = _
  simp only [hm,hr,hu,hv,hy,hz,he,hc,Nat.cast_zero,neg_zero,Phase4AGroup.term]

abbrev Phase4ACheckedQWords := QChartWindow 0 7474 phase4aGroups

private theorem lookup_congr {xs ys : List (Phase4AGroup × Phase4AAtom)} (h : xs = ys)
    (i : Nat) (hx : i < xs.length) (hy : i < ys.length) :
    (xs[i]).1.term (xs[i]).2 = (ys[i]).1.term (ys[i]).2 := by subst ys; rfl

private theorem zeroTerm_get (flag : Bool) {n : Nat} (eq : n = (phase4aZeroSector flag).length)
    (i : Fin n) (hi : i.val < (phase4aZeroSector flag).length) :
    ((phase4aZeroSector flag)[i.val]).1.term ((phase4aZeroSector flag)[i.val]).2 =
    phase4aZeroTerm flag (i.cast eq) := rfl

set_option maxRecDepth 25000 in
private theorem chart_decodes (verified : Phase4ACheckedQWords) (i : Fin 7474) :
    phase4aDecode (phase4aChartZeroWord i.val) =
    phase4aZeroTerm true (i.cast phase4aZeroSize_true.symm) := by
  have hi : i.val < (qGroupChart phase4aGroups).length := by
    rw [verified.size]; exact i.isLt
  have h := qCheckGroup_at verified.valid i.val hi
  rw [Nat.zero_add] at h
  have hd := decoded_group (w := phase4aChartZeroWord i.val)
    (x := (qGroupChart phase4aGroups)[i.val]'hi) h
  have hy : i.val < (phase4aZeroSector true).length := by rw [phase4aZeroSize_true]; exact i.isLt
  have hs : qGroupChart phase4aGroups = phase4aZeroSector true := by
    simp only [phase4aZeroSector,qGroupChart,ite_true]
  have mid := @lookup_congr (qGroupChart phase4aGroups) (phase4aZeroSector true) hs i.val hi hy
  have right := zeroTerm_get true phase4aZeroSize_true.symm i hy
  exact hd.trans (mid.trans right)

theorem phase4a_q_term_word (verified : Phase4ACheckedQWords) (i : Fin phase4aQChartCount) :
    phase4aQChartTerm i = phase4aDecode (phase4aQWord i.val) := by
  change (fun j : Fin (139273+7474) => phase4aQChartTerm j = phase4aDecode (phase4aQWord j.val)) i
  apply Fin.addCases (motive := fun j : Fin (139273+7474) =>
    phase4aQChartTerm j = phase4aDecode (phase4aQWord j.val)) _ _ i
  · intro j
    simp [phase4aQChartTerm,Fin.addCases_left,phase4aCommon,phase4aQWord,j.isLt]
  · intro j
    simpa [phase4aQChartTerm,Fin.addCases_right,phase4aQWord] using (chart_decodes verified j).symm

end
end RefinedBMV.AllNCubic.Interior
