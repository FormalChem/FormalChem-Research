import Tail122_102X16

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece16_52 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 52 55 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_55 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 55 58 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_58 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 58 61 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_61 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 61 64 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_64 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 64 67 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_67 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 67 68 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

theorem col16_52 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 52 68 :=
  (Range.join (Range.join piece16_52 (Range.join piece16_55 piece16_58)) (Range.join piece16_61 (Range.join piece16_64 piece16_67)))

end RefinedBMV.Phase7H.Newton.Sweep.R122_102
