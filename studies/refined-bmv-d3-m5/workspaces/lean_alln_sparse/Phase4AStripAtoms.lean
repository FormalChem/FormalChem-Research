import Phase4AStripContraction
import Phase4AWordSound
namespace RefinedBMV.AllNCubic.Interior.Phase4AStrip
noncomputable section

def wordAtom (w : Nat) : Atom :=
  ⟨⟨-(phase4aWordDigit w 0 : ℤ),phase4aWordDigit w 2,phase4aWordDigit w 4⟩,
   ⟨-(phase4aWordDigit w 1 : ℤ),phase4aWordDigit w 3,phase4aWordDigit w 5⟩,
   phase4aWordDigit w 6,phase4aSignedCoefficient w⟩

theorem word_term (w : Nat) : (wordAtom w).term = phase4aDecode w := rfl

def groupAtom (v : Phase4AGroup × Phase4AAtom) : Atom :=
  ⟨⟨-(v.1.m:ℤ),v.1.u,v.1.y⟩,⟨0,v.2.v,v.1.z+v.2.h⟩,v.1.eps+v.2.h,v.2.c⟩

def sourceAtom (i : Fin phase4aCount) : Atom := wordAtom (phase4aOrigWord i.val)

theorem sourceAtom_term (h : Phase4ACheckedWords) (i : Fin phase4aCount) :
    (sourceAtom i).term = phase4aTerm i := (phase4a_term_word h i).symm

private def zeroAtom (flag : Bool) (i : Fin (phase4aZeroSector flag).length) :=
  groupAtom ((phase4aZeroSector flag)[i.val])

private theorem zeroAtom_term (flag : Bool) (i : Fin (phase4aZeroSector flag).length) :
    (zeroAtom flag i).term=phase4aZeroTerm flag i := rfl

def qChartAtom : Fin phase4aQChartCount → Atom :=
  Fin.addCases (motive := fun _ : Fin (139273+7474) => Atom)
    (fun i => wordAtom (Phase4ACommonTermsWord i.val))
    (fun i : Fin 7474 => zeroAtom true (i.cast phase4aZeroSize_true.symm))

theorem qChartAtom_term (i : Fin phase4aQChartCount) : (qChartAtom i).term = phase4aQChartTerm i := by
  change (fun i : Fin (139273+7474) => (qChartAtom i).term = phase4aQChartTerm i) i
  apply Fin.addCases (motive := fun i : Fin (139273+7474) => (qChartAtom i).term=phase4aQChartTerm i) _ _ i
  · intro j; simp [qChartAtom,phase4aQChartTerm,phase4aCommon,word_term]
  · intro j
    simp only [qChartAtom,phase4aQChartTerm,Fin.addCases_right,zeroAtom_term]

end
end RefinedBMV.AllNCubic.Interior.Phase4AStrip
