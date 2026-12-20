import Tail113X2

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece2_64 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 64 67 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_67 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 67 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_70 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 70 73 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

theorem col2_3Part0 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 64 73 :=
  (Range.join piece2_64 (Range.join piece2_67 piece2_70))

end RefinedBMV.Phase7H.Newton.Sweep.R113
