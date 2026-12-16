import Tail122_102X3

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece3_36 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 36 39 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_39 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 39 42 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_42 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 42 45 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_45 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 45 48 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_48 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 48 51 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_51 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 51 52 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

theorem col3_36 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 36 52 :=
  (Range.join (Range.join piece3_36 (Range.join piece3_39 piece3_42)) (Range.join piece3_45 (Range.join piece3_48 piece3_51)))

end RefinedBMV.Phase7H.Newton.Sweep.R122_102
