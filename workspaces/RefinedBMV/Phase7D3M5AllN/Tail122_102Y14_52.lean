import Tail122_102X14

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece14_52 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 52 55 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_55 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 55 58 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_58 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 58 61 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_61 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 61 64 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_64 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 64 67 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_67 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 67 68 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

theorem col14_52 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 52 68 :=
  (Range.join (Range.join piece14_52 (Range.join piece14_55 piece14_58)) (Range.join piece14_61 (Range.join piece14_64 piece14_67)))

end RefinedBMV.Phase7H.Newton.Sweep.R122_102
