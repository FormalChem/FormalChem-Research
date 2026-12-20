import Tail221_102X8

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece8_20 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 20 23 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p8) (by decide +kernel)

private theorem piece8_23 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 23 26 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p8) (by decide +kernel)

private theorem piece8_26 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 26 29 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p8) (by decide +kernel)

private theorem piece8_29 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 29 32 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p8) (by decide +kernel)

private theorem piece8_32 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 32 35 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p8) (by decide +kernel)

private theorem piece8_35 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 35 36 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p8) (by decide +kernel)

theorem col8_20 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 20 36 :=
  (Range.join (Range.join piece8_20 (Range.join piece8_23 piece8_26)) (Range.join piece8_29 (Range.join piece8_32 piece8_35)))

end RefinedBMV.Phase7H.Newton.Sweep.R221_102
