import Tail221_102X6

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece6_4 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 4 7 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_7 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 7 10 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_10 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 10 13 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_13 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 13 16 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_16 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 16 19 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_19 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 19 20 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

theorem col6_4 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 4 20 :=
  (Range.join (Range.join piece6_4 (Range.join piece6_7 piece6_10)) (Range.join piece6_13 (Range.join piece6_16 piece6_19)))

end RefinedBMV.Phase7H.Newton.Sweep.R221_102
