import Tail122_102X16

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece16_36 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 36 39 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_39 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 39 42 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_42 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 42 45 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_45 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 45 48 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_48 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 48 51 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_51 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 51 52 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

theorem col16_36 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 36 52 :=
  (Range.join (Range.join piece16_36 (Range.join piece16_39 piece16_42)) (Range.join piece16_45 (Range.join piece16_48 piece16_51)))

end RefinedBMV.Phase7H.Newton.Sweep.R122_102
