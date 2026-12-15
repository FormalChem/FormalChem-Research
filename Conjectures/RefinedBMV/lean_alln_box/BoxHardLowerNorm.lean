import BoxHardLowerNormG
import BoxHardLowerNormH
import BoxHardLowerNormP
import BoxHardLowerNormQ

namespace RefinedBMV.AllNCubic.Interior

private def radix : Int := (1 <<< 952 : Nat)
private def modulus : Int := (1 <<< 94248 : Nat)
private def positive := boxRowTriple modulus BoxHardLowerNormGRows BoxHardLowerNormHRows 18
private def negative := boxRowTriple modulus BoxHardLowerNormPRows BoxHardLowerNormQRows 18
def boxHardLowerNormAt (l : Nat) : Int :=
  let z := (positive+negative) / ((1 <<< (952*l) : Nat) : Int)
  z % radix

end RefinedBMV.AllNCubic.Interior
