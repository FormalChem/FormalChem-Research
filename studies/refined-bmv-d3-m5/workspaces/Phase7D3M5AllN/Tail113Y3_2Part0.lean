import Tail113X3

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece3_44 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 44 47 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_47 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 47 50 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_50 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 50 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

theorem col3_2Part0 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 44 53 :=
  (Range.join piece3_44 (Range.join piece3_47 piece3_50))

end RefinedBMV.Phase7H.Newton.Sweep.R113
