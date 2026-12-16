import Tail311_102X15

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece15_4 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 4 7 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_7 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 7 10 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_10 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 10 13 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_13 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 13 16 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_16 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 16 19 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_19 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 19 20 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

theorem col15_4 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 4 20 :=
  (Range.join (Range.join piece15_4 (Range.join piece15_7 piece15_10)) (Range.join piece15_13 (Range.join piece15_16 piece15_19)))

end RefinedBMV.Phase7H.Newton.Sweep.R311_102
