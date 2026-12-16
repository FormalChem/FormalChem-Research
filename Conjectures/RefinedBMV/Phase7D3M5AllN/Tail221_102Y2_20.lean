import Tail221_102X2

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece2_20 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 20 23 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_23 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 23 26 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_26 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 26 29 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_29 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 29 32 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_32 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 32 35 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_35 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 35 36 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

theorem col2_20 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 20 36 :=
  (Range.join (Range.join piece2_20 (Range.join piece2_23 piece2_26)) (Range.join piece2_29 (Range.join piece2_32 piece2_35)))

end RefinedBMV.Phase7H.Newton.Sweep.R221_102
