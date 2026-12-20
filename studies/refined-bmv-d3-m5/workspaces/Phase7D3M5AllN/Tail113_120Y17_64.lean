import Tail113_120X17

namespace RefinedBMV.Phase7H.Newton.Sweep.R113_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece17_64 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 64 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_70 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 70 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_76 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 76 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_82 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

theorem col17_64 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 64 83 :=
  (Range.join (Range.join piece17_64 piece17_70) (Range.join piece17_76 piece17_82))

end RefinedBMV.Phase7H.Newton.Sweep.R113_120
