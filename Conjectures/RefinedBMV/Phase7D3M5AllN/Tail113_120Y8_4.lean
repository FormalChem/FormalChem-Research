import Tail113_120X8

namespace RefinedBMV.Phase7H.Newton.Sweep.R113_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece8_4 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 4 10 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p8) (by decide +kernel)

private theorem piece8_10 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 10 16 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p8) (by decide +kernel)

private theorem piece8_16 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 16 22 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p8) (by decide +kernel)

private theorem piece8_22 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 22 28 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p8) (by decide +kernel)

private theorem piece8_28 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 28 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p8) (by decide +kernel)

theorem col8_4 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 4 34 :=
  (Range.join (Range.join piece8_4 piece8_10) (Range.join piece8_16 (Range.join piece8_22 piece8_28)))

end RefinedBMV.Phase7H.Newton.Sweep.R113_120
