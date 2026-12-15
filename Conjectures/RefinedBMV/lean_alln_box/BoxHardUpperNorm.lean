import BoxHardUpperNormG
import BoxHardUpperNormH
import BoxHardUpperNormP
import BoxHardUpperNormQ

namespace RefinedBMV.AllNCubic.Interior

private def radix : Int := (1 <<< 952 : Nat)
private def modulus : Int := (1 <<< 94248 : Nat)
private def positive := boxRowTriple modulus BoxHardUpperNormGRows BoxHardUpperNormHRows 18
private def negative := boxRowTriple modulus BoxHardUpperNormPRows BoxHardUpperNormQRows 18
def boxHardUpperNormAt (l : Nat) : Int :=
  let z := (positive+negative) / ((1 <<< (952*l) : Nat) : Int)
  z % radix

end RefinedBMV.AllNCubic.Interior
