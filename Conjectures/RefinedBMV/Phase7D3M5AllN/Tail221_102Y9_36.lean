import Tail221_102X9

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece9_36 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 36 39 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_39 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 39 42 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_42 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 42 45 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_45 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 45 48 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_48 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 48 51 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_51 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 51 52 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

theorem col9_36 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 36 52 :=
  (Range.join (Range.join piece9_36 (Range.join piece9_39 piece9_42)) (Range.join piece9_45 (Range.join piece9_48 piece9_51)))

end RefinedBMV.Phase7H.Newton.Sweep.R221_102
