import Tail212_120X9

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece9_4 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 4 10 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_10 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 10 16 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_16 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 16 22 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_22 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 22 28 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_28 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 28 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

theorem col9_4 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 4 34 :=
  (Range.join (Range.join piece9_4 piece9_10) (Range.join piece9_16 (Range.join piece9_22 piece9_28)))

end RefinedBMV.Phase7H.Newton.Sweep.R212_120
