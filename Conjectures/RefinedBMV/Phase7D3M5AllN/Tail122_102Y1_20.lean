import Tail122_102X1

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece1_20 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 20 23 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

private theorem piece1_23 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 23 26 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

private theorem piece1_26 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 26 29 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

private theorem piece1_29 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 29 32 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

private theorem piece1_32 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 32 35 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

private theorem piece1_35 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 35 36 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

theorem col1_20 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 20 36 :=
  (Range.join (Range.join piece1_20 (Range.join piece1_23 piece1_26)) (Range.join piece1_29 (Range.join piece1_32 piece1_35)))

end RefinedBMV.Phase7H.Newton.Sweep.R122_102
