import Tail122_102X9

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece9_4 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 4 7 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_7 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 7 10 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_10 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 10 13 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_13 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 13 16 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_16 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 16 19 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_19 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 19 20 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

theorem col9_4 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 4 20 :=
  (Range.join (Range.join piece9_4 (Range.join piece9_7 piece9_10)) (Range.join piece9_13 (Range.join piece9_16 piece9_19)))

end RefinedBMV.Phase7H.Newton.Sweep.R122_102
