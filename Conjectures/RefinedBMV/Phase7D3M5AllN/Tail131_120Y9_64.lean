import Tail131_120X9

namespace RefinedBMV.Phase7H.Newton.Sweep.R131_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece9_64 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 64 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_70 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 70 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_76 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 76 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_82 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

theorem col9_64 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 64 83 :=
  (Range.join (Range.join piece9_64 piece9_70) (Range.join piece9_76 piece9_82))

end RefinedBMV.Phase7H.Newton.Sweep.R131_120
