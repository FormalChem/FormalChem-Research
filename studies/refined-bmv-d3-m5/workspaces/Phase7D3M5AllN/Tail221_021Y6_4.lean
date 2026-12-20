import Tail221_021X6

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_021

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece6_4 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 4 14 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_14 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 14 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_24 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 24 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_34 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 34 43 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

theorem col6_4 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 4 43 :=
  (Range.join (Range.join piece6_4 piece6_14) (Range.join piece6_24 piece6_34))

end RefinedBMV.Phase7H.Newton.Sweep.R221_021
