import Tail122_120X1

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece1_64 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 64 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

private theorem piece1_70 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 70 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

private theorem piece1_76 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 76 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

private theorem piece1_82 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

theorem col1_64 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 64 83 :=
  (Range.join (Range.join piece1_64 piece1_70) (Range.join piece1_76 piece1_82))

end RefinedBMV.Phase7H.Newton.Sweep.R122_120
