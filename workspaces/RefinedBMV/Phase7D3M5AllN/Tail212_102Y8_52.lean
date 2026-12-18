import Tail212_102X8

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece8_52 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 52 55 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p8) (by decide +kernel)

private theorem piece8_55 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 55 58 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p8) (by decide +kernel)

private theorem piece8_58 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 58 61 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p8) (by decide +kernel)

private theorem piece8_61 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 61 64 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p8) (by decide +kernel)

private theorem piece8_64 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 64 67 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p8) (by decide +kernel)

private theorem piece8_67 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 67 68 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p8) (by decide +kernel)

theorem col8_52 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 52 68 :=
  (Range.join (Range.join piece8_52 (Range.join piece8_55 piece8_58)) (Range.join piece8_61 (Range.join piece8_64 piece8_67)))

end RefinedBMV.Phase7H.Newton.Sweep.R212_102
