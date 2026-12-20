import Tail113X3

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece3_24 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 24 27 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_27 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 27 30 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_30 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 30 33 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_33 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 33 36 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_36 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 36 39 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_39 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 39 42 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_42 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 42 44 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

theorem col3_1 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 24 44 :=
  (Range.join (Range.join piece3_24 (Range.join piece3_27 piece3_30)) (Range.join (Range.join piece3_33 piece3_36) (Range.join piece3_39 piece3_42)))

end RefinedBMV.Phase7H.Newton.Sweep.R113
