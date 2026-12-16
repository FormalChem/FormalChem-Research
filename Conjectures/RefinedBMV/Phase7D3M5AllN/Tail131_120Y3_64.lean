import Tail131_120X3

namespace RefinedBMV.Phase7H.Newton.Sweep.R131_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece3_64 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 64 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_70 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 70 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_76 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 76 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_82 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

theorem col3_64 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 64 83 :=
  (Range.join (Range.join piece3_64 piece3_70) (Range.join piece3_76 piece3_82))

end RefinedBMV.Phase7H.Newton.Sweep.R131_120
