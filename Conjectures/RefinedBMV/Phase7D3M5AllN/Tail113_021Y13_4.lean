import Tail113_021X13

namespace RefinedBMV.Phase7H.Newton.Sweep.R113_021

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece13_4 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 4 14 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p13) (by decide +kernel)

private theorem piece13_14 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 14 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p13) (by decide +kernel)

private theorem piece13_24 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 24 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p13) (by decide +kernel)

private theorem piece13_34 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 34 44 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p13) (by decide +kernel)

private theorem piece13_44 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 44 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p13) (by decide +kernel)

theorem col13_4 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 4 53 :=
  (Range.join (Range.join piece13_4 piece13_14) (Range.join piece13_24 (Range.join piece13_34 piece13_44)))

end RefinedBMV.Phase7H.Newton.Sweep.R113_021
