import Tail131_102X14

namespace RefinedBMV.Phase7H.Newton.Sweep.R131_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece14_36 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 36 39 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_39 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 39 42 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_42 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 42 45 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_45 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 45 48 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_48 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 48 51 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_51 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 51 52 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

theorem col14_36 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 36 52 :=
  (Range.join (Range.join piece14_36 (Range.join piece14_39 piece14_42)) (Range.join piece14_45 (Range.join piece14_48 piece14_51)))

end RefinedBMV.Phase7H.Newton.Sweep.R131_102
