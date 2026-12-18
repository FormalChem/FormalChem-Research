import Tail122_102X5

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece5_52 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 52 55 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_55 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 55 58 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_58 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 58 61 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_61 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 61 64 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_64 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 64 67 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_67 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 67 68 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

theorem col5_52 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 52 68 :=
  (Range.join (Range.join piece5_52 (Range.join piece5_55 piece5_58)) (Range.join piece5_61 (Range.join piece5_64 piece5_67)))

end RefinedBMV.Phase7H.Newton.Sweep.R122_102
