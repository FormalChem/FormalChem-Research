import Tail212_102X14

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece14_4 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 4 7 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_7 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 7 10 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_10 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 10 13 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_13 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 13 16 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_16 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 16 19 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_19 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 19 20 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

theorem col14_4 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 4 20 :=
  (Range.join (Range.join piece14_4 (Range.join piece14_7 piece14_10)) (Range.join piece14_13 (Range.join piece14_16 piece14_19)))

end RefinedBMV.Phase7H.Newton.Sweep.R212_102
