import Tail113_021X6

namespace RefinedBMV.Phase7H.Newton.Sweep.R113_021

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece6_4 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 4 14 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_14 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 14 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_24 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 24 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_34 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 34 44 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_44 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 44 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

theorem col6_4 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 4 53 :=
  (Range.join (Range.join piece6_4 piece6_14) (Range.join piece6_24 (Range.join piece6_34 piece6_44)))

end RefinedBMV.Phase7H.Newton.Sweep.R113_021
