import Tail131_120X14

namespace RefinedBMV.Phase7H.Newton.Sweep.R131_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece14_64 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 64 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_70 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 70 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_76 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 76 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_82 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

theorem col14_64 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 64 83 :=
  (Range.join (Range.join piece14_64 piece14_70) (Range.join piece14_76 piece14_82))

end RefinedBMV.Phase7H.Newton.Sweep.R131_120
