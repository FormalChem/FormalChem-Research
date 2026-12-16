import Tail113X10

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece10_4 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 4 7 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_7 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 7 10 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_10 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 10 13 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_13 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 13 16 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_16 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 16 19 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_19 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 19 22 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_22 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 22 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

theorem col10_0 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 4 24 :=
  (Range.join (Range.join piece10_4 (Range.join piece10_7 piece10_10)) (Range.join (Range.join piece10_13 piece10_16) (Range.join piece10_19 piece10_22)))

end RefinedBMV.Phase7H.Newton.Sweep.R113
