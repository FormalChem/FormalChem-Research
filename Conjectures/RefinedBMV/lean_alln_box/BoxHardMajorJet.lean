import BoxHardMajorJetG
import BoxHardMajorJetH
import BoxHardMajorJetP
import BoxHardMajorJetQ

namespace RefinedBMV.AllNCubic.Interior

private def radix : Int := (1 <<< 1000 : Nat)
private def modulus : Int := (1 <<< 14355000 : Nat)
private def positive := boxRowTriple modulus BoxHardMajorJetGRows BoxHardMajorJetHRows 18
private def negative := boxRowTriple modulus BoxHardMajorJetPRows BoxHardMajorJetQRows 18
def boxHardMajorJetAt (l : Nat) : Int :=
  let z := (positive+negative) / ((1 <<< (145000*l) : Nat) : Int)
  (z % ((1 <<< 49000 : Nat) : Int)) % (radix-1)

end RefinedBMV.AllNCubic.Interior
