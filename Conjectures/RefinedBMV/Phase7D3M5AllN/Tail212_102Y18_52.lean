import Tail212_102X18

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece18_52 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 52 55 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_55 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 55 58 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_58 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 58 61 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_61 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 61 64 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_64 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 64 67 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_67 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 67 68 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

theorem col18_52 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 52 68 :=
  (Range.join (Range.join piece18_52 (Range.join piece18_55 piece18_58)) (Range.join piece18_61 (Range.join piece18_64 piece18_67)))

end RefinedBMV.Phase7H.Newton.Sweep.R212_102
