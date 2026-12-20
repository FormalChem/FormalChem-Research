import BoxHardMass
import BoxHardLowerNorm
import BoxHardUpperNorm
import BoxHardMajorJet
import BoxHard48

namespace RefinedBMV.AllNCubic.Interior

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private def expected : Array BoxIntegerJet := #[BoxHard48Jet18_88, BoxHard48Jet18_89, BoxHard48Jet18_90, BoxHard48Jet18_91, BoxHard48Jet18_92, BoxHard48Jet18_93, BoxHard48Jet18_94, BoxHard48Jet18_95, BoxHard48Jet18_96, BoxHard48Jet18_97, BoxHard48Jet18_98]

theorem box_hard_error_replay : (List.range 11).all (fun i =>
  let l := i+88
  let rounding := boxHardUpperNormAt l - boxHardLowerNormAt l
  let tail := boxHardMassAt l - boxHardMajorJetAt l
  decide (0 ≤ rounding ∧ 0 ≤ tail ∧ rounding+tail = (expected[i]?.getD default).err)) = true := by
  decide +kernel

end RefinedBMV.AllNCubic.Interior
