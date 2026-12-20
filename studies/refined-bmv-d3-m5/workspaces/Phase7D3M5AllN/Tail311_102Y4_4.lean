import Tail311_102X4

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece4_4 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 4 7 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

private theorem piece4_7 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 7 10 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

private theorem piece4_10 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 10 13 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

private theorem piece4_13 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 13 16 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

private theorem piece4_16 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 16 19 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

private theorem piece4_19 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 19 20 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

theorem col4_4 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 4 20 :=
  (Range.join (Range.join piece4_4 (Range.join piece4_7 piece4_10)) (Range.join piece4_13 (Range.join piece4_16 piece4_19)))

end RefinedBMV.Phase7H.Newton.Sweep.R311_102
