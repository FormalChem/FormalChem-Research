import Tail221_120X16

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece16_4 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 4 10 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_10 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 10 16 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_16 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 16 22 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_22 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 22 28 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_28 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 28 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

theorem col16_4 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 4 34 :=
  (Range.join (Range.join piece16_4 piece16_10) (Range.join piece16_16 (Range.join piece16_22 piece16_28)))

end RefinedBMV.Phase7H.Newton.Sweep.R221_120
