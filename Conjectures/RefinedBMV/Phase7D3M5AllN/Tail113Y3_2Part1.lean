import Tail113X3

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece3_53 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 53 56 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_56 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 56 59 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_59 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 59 62 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

theorem col3_2Part1 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 53 62 :=
  (Range.join piece3_53 (Range.join piece3_56 piece3_59))

end RefinedBMV.Phase7H.Newton.Sweep.R113
