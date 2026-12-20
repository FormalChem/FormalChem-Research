import BoxInputPX
import BoxInputPM
import BoxInputPA
import BoxInputPY
import BoxInputPData

namespace RefinedBMV.AllNCubic.Interior

def boxPProducts : BoxTerms :=
  BoxNorm.mulTerms (boxInputPX.map BoxAtom.toTerm) (boxInputPM.map BoxAtom.toTerm) ++
  BoxNorm.mulTerms (boxInputPA.map BoxAtom.toTerm) (boxInputPY.map BoxAtom.toTerm)

def boxPSlice (i : ℕ) (s : BoxTerms) : BoxTerms :=
  s.filter (fun a => decide (min 9 a.1.betaGap = i))

end RefinedBMV.AllNCubic.Interior
