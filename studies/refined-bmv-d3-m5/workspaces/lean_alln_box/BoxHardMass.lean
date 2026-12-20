import BoxHardMassG
import BoxHardMassH
import BoxHardMassP
import BoxHardMassQ

namespace RefinedBMV.AllNCubic.Interior

private def radix : Int := (1 <<< 1000 : Nat)
private def modulus : Int := (1 <<< 99000 : Nat)
private def positive := boxRowTriple modulus BoxHardMassGRows BoxHardMassHRows 18
private def negative := boxRowTriple modulus BoxHardMassPRows BoxHardMassQRows 18
def boxHardMassAt (l : Nat) : Int :=
  let z := (positive+negative) / ((1 <<< (1000*l) : Nat) : Int)
  z % radix

end RefinedBMV.AllNCubic.Interior
