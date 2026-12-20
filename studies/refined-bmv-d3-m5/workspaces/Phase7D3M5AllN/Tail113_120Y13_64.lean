import Tail113_120X13

namespace RefinedBMV.Phase7H.Newton.Sweep.R113_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece13_64 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 64 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p13) (by decide +kernel)

private theorem piece13_70 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 70 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p13) (by decide +kernel)

private theorem piece13_76 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 76 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p13) (by decide +kernel)

private theorem piece13_82 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p13) (by decide +kernel)

theorem col13_64 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 64 83 :=
  (Range.join (Range.join piece13_64 piece13_70) (Range.join piece13_76 piece13_82))

end RefinedBMV.Phase7H.Newton.Sweep.R113_120
