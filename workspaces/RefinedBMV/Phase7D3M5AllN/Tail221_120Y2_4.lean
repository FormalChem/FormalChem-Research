import Tail221_120X2

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece2_4 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 4 10 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_10 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 10 16 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_16 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 16 22 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_22 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 22 28 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_28 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 28 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

theorem col2_4 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 4 34 :=
  (Range.join (Range.join piece2_4 piece2_10) (Range.join piece2_16 (Range.join piece2_22 piece2_28)))

end RefinedBMV.Phase7H.Newton.Sweep.R221_120
