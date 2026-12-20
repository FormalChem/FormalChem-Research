import Tail221_102X15

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece15_20 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 20 23 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_23 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 23 26 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_26 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 26 29 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_29 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 29 32 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_32 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 32 35 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_35 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 35 36 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

theorem col15_20 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 20 36 :=
  (Range.join (Range.join piece15_20 (Range.join piece15_23 piece15_26)) (Range.join piece15_29 (Range.join piece15_32 piece15_35)))

end RefinedBMV.Phase7H.Newton.Sweep.R221_102
