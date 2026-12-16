import Tail122_120X4

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece4_64 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 64 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

private theorem piece4_70 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 70 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

private theorem piece4_76 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 76 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

private theorem piece4_82 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

theorem col4_64 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 64 83 :=
  (Range.join (Range.join piece4_64 piece4_70) (Range.join piece4_76 piece4_82))

end RefinedBMV.Phase7H.Newton.Sweep.R122_120
