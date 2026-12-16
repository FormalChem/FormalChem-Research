import Tail122_021X2

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_021

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece2_4 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 4 14 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_14 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 14 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_24 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 24 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_34 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 34 44 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_44 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 44 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

theorem col2_4 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 4 53 :=
  (Range.join (Range.join piece2_4 piece2_14) (Range.join piece2_24 (Range.join piece2_34 piece2_44)))

end RefinedBMV.Phase7H.Newton.Sweep.R122_021
