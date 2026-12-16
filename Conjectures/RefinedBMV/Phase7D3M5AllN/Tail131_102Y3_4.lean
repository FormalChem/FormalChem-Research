import Tail131_102X3

namespace RefinedBMV.Phase7H.Newton.Sweep.R131_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece3_4 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 4 7 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_7 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 7 10 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_10 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 10 13 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_13 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 13 16 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_16 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 16 19 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_19 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 19 20 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

theorem col3_4 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 4 20 :=
  (Range.join (Range.join piece3_4 (Range.join piece3_7 piece3_10)) (Range.join piece3_13 (Range.join piece3_16 piece3_19)))

end RefinedBMV.Phase7H.Newton.Sweep.R131_102
