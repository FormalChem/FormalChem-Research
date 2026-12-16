import Tail212_102X1

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece1_4 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 4 7 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

private theorem piece1_7 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 7 10 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

private theorem piece1_10 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 10 13 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

private theorem piece1_13 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 13 16 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

private theorem piece1_16 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 16 19 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

private theorem piece1_19 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 19 20 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

theorem col1_4 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 4 20 :=
  (Range.join (Range.join piece1_4 (Range.join piece1_7 piece1_10)) (Range.join piece1_13 (Range.join piece1_16 piece1_19)))

end RefinedBMV.Phase7H.Newton.Sweep.R212_102
