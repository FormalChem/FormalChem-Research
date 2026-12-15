import BoxOuter
import BoxInputG
import BoxInputH
import BoxInputPData
import BoxInputQ

namespace RefinedBMV.AllNCubic.Interior
noncomputable section

def boxFullOuter (kb lb d k : ℕ) : BoxOuter :=
  boxLineTriple (boxOuterInput boxInputG kb lb d) (boxOuterInput boxInputH kb lb d) k -
  boxLineTriple (boxOuterInput boxInputP kb lb d) (boxOuterInput boxInputQ kb lb d) k

end
end RefinedBMV.AllNCubic.Interior
