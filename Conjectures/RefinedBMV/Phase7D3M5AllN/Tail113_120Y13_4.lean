import Tail113_120X13

namespace RefinedBMV.Phase7H.Newton.Sweep.R113_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece13_4 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 4 10 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p13) (by decide +kernel)

private theorem piece13_10 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 10 16 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p13) (by decide +kernel)

private theorem piece13_16 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 16 22 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p13) (by decide +kernel)

private theorem piece13_22 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 22 28 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p13) (by decide +kernel)

private theorem piece13_28 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 28 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p13) (by decide +kernel)

theorem col13_4 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 4 34 :=
  (Range.join (Range.join piece13_4 piece13_10) (Range.join piece13_16 (Range.join piece13_22 piece13_28)))

end RefinedBMV.Phase7H.Newton.Sweep.R113_120
