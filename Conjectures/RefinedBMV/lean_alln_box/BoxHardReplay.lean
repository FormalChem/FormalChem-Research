import BoxHardGRows
import BoxHardHRows
import BoxHardPRows
import BoxHardQRows
import BoxHard48

namespace RefinedBMV.AllNCubic.Interior

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def hardWidth : Nat := 952
private def hardSlots : Nat := 14355
private def hardModulus : Int := (1 <<< (hardWidth*hardSlots) : Nat)
private def hardBias : Int := ((1 <<< (hardWidth-1) : Nat) : Int) *
  ((hardModulus-1) / (((1 <<< hardWidth : Nat) : Int)-1))
private def hardSigned : Int := boxRowTriple hardModulus boxHardGRows boxHardHRows 18 -
  boxRowTriple hardModulus boxHardPRows boxHardQRows 18
private def hardExpected : Array BoxIntegerJet := #[BoxHard48Jet18_88, BoxHard48Jet18_89, BoxHard48Jet18_90, BoxHard48Jet18_91, BoxHard48Jet18_92, BoxHard48Jet18_93, BoxHard48Jet18_94, BoxHard48Jet18_95, BoxHard48Jet18_96, BoxHard48Jet18_97, BoxHard48Jet18_98]

theorem box_hard_signed_replay : (List.range 11).all (fun i =>
  let offset := hardWidth*(145*(88+i))
  let width := hardWidth*49
  let block := ((hardSigned+hardBias) / ((1 <<< offset : Nat) : Int)) % ((1 <<< width : Nat) : Int)
  block == boxUnsignedBlock hardWidth ((hardExpected[i]?.getD default).coeffs)) = true := by
  decide +kernel

end RefinedBMV.AllNCubic.Interior
