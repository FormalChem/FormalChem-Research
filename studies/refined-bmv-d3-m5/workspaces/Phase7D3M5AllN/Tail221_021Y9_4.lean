import Tail221_021X9

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_021

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece9_4 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 4 14 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_14 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 14 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_24 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 24 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_34 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 34 43 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

theorem col9_4 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 4 43 :=
  (Range.join (Range.join piece9_4 piece9_14) (Range.join piece9_24 piece9_34))

end RefinedBMV.Phase7H.Newton.Sweep.R221_021
