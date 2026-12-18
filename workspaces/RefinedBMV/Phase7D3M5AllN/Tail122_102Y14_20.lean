import Tail122_102X14

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece14_20 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 20 23 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_23 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 23 26 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_26 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 26 29 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_29 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 29 32 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_32 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 32 35 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_35 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 35 36 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

theorem col14_20 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 20 36 :=
  (Range.join (Range.join piece14_20 (Range.join piece14_23 piece14_26)) (Range.join piece14_29 (Range.join piece14_32 piece14_35)))

end RefinedBMV.Phase7H.Newton.Sweep.R122_102
