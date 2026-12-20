import Tail221_102X6

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece6_36 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 36 39 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_39 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 39 42 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_42 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 42 45 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_45 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 45 48 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_48 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 48 51 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_51 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 51 52 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

theorem col6_36 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 36 52 :=
  (Range.join (Range.join piece6_36 (Range.join piece6_39 piece6_42)) (Range.join piece6_45 (Range.join piece6_48 piece6_51)))

end RefinedBMV.Phase7H.Newton.Sweep.R221_102
