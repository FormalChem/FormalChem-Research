import Tail311_102X0

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece0_36 : Range (fun n => verifyColumn fmt ys exceptY p0 n = true) 36 39 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p0) (by decide +kernel)

private theorem piece0_39 : Range (fun n => verifyColumn fmt ys exceptY p0 n = true) 39 42 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p0) (by decide +kernel)

private theorem piece0_42 : Range (fun n => verifyColumn fmt ys exceptY p0 n = true) 42 45 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p0) (by decide +kernel)

private theorem piece0_45 : Range (fun n => verifyColumn fmt ys exceptY p0 n = true) 45 48 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p0) (by decide +kernel)

private theorem piece0_48 : Range (fun n => verifyColumn fmt ys exceptY p0 n = true) 48 51 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p0) (by decide +kernel)

private theorem piece0_51 : Range (fun n => verifyColumn fmt ys exceptY p0 n = true) 51 52 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p0) (by decide +kernel)

theorem col0_36 : Range (fun n => verifyColumn fmt ys exceptY p0 n = true) 36 52 :=
  (Range.join (Range.join piece0_36 (Range.join piece0_39 piece0_42)) (Range.join piece0_45 (Range.join piece0_48 piece0_51)))

end RefinedBMV.Phase7H.Newton.Sweep.R311_102
