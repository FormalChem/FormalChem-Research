import Tail122_120X1

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece1_4 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 4 10 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

private theorem piece1_10 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 10 16 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

private theorem piece1_16 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 16 22 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

private theorem piece1_22 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 22 28 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

private theorem piece1_28 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 28 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

theorem col1_4 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 4 34 :=
  (Range.join (Range.join piece1_4 piece1_10) (Range.join piece1_16 (Range.join piece1_22 piece1_28)))

end RefinedBMV.Phase7H.Newton.Sweep.R122_120
