import Tail122_201X5

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_201

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece5_4 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 4 14 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_14 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 14 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_24 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 24 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_34 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 34 44 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_44 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 44 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

theorem col5_4 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 4 53 :=
  (Range.join (Range.join piece5_4 piece5_14) (Range.join piece5_24 (Range.join piece5_34 piece5_44)))

end RefinedBMV.Phase7H.Newton.Sweep.R122_201
