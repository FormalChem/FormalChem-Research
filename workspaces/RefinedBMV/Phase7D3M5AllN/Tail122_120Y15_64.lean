import Tail122_120X15

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece15_64 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 64 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_70 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 70 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_76 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 76 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_82 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

theorem col15_64 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 64 83 :=
  (Range.join (Range.join piece15_64 piece15_70) (Range.join piece15_76 piece15_82))

end RefinedBMV.Phase7H.Newton.Sweep.R122_120
