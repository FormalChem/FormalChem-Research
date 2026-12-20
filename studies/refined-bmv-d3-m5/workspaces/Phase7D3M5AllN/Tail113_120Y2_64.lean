import Tail113_120X2

namespace RefinedBMV.Phase7H.Newton.Sweep.R113_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece2_64 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 64 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_70 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 70 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_76 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 76 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_82 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

theorem col2_64 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 64 83 :=
  (Range.join (Range.join piece2_64 piece2_70) (Range.join piece2_76 piece2_82))

end RefinedBMV.Phase7H.Newton.Sweep.R113_120
