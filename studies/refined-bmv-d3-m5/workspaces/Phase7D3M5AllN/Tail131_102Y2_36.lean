import Tail131_102X2

namespace RefinedBMV.Phase7H.Newton.Sweep.R131_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece2_36 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 36 39 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_39 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 39 42 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_42 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 42 45 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_45 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 45 48 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_48 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 48 51 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_51 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 51 52 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

theorem col2_36 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 36 52 :=
  (Range.join (Range.join piece2_36 (Range.join piece2_39 piece2_42)) (Range.join piece2_45 (Range.join piece2_48 piece2_51)))

end RefinedBMV.Phase7H.Newton.Sweep.R131_102
