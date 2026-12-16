import Tail311_102X10

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece10_20 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 20 23 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_23 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 23 26 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_26 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 26 29 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_29 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 29 32 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_32 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 32 35 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_35 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 35 36 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

theorem col10_20 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 20 36 :=
  (Range.join (Range.join piece10_20 (Range.join piece10_23 piece10_26)) (Range.join piece10_29 (Range.join piece10_32 piece10_35)))

end RefinedBMV.Phase7H.Newton.Sweep.R311_102
