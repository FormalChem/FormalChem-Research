import Tail221_102X10

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece10_36 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 36 39 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_39 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 39 42 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_42 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 42 45 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_45 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 45 48 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_48 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 48 51 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_51 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 51 52 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

theorem col10_36 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 36 52 :=
  (Range.join (Range.join piece10_36 (Range.join piece10_39 piece10_42)) (Range.join piece10_45 (Range.join piece10_48 piece10_51)))

end RefinedBMV.Phase7H.Newton.Sweep.R221_102
