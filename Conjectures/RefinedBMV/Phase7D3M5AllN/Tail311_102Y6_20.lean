import Tail311_102X6

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece6_20 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 20 23 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_23 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 23 26 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_26 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 26 29 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_29 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 29 32 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_32 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 32 35 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_35 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 35 36 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

theorem col6_20 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 20 36 :=
  (Range.join (Range.join piece6_20 (Range.join piece6_23 piece6_26)) (Range.join piece6_29 (Range.join piece6_32 piece6_35)))

end RefinedBMV.Phase7H.Newton.Sweep.R311_102
