import Tail113_120X12

namespace RefinedBMV.Phase7H.Newton.Sweep.R113_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece12_64 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 64 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_70 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 70 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_76 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 76 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_82 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

theorem col12_64 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 64 83 :=
  (Range.join (Range.join piece12_64 piece12_70) (Range.join piece12_76 piece12_82))

end RefinedBMV.Phase7H.Newton.Sweep.R113_120
