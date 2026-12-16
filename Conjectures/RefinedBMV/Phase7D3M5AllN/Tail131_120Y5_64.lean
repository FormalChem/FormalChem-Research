import Tail131_120X5

namespace RefinedBMV.Phase7H.Newton.Sweep.R131_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece5_64 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 64 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_70 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 70 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_76 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 76 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_82 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

theorem col5_64 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 64 83 :=
  (Range.join (Range.join piece5_64 piece5_70) (Range.join piece5_76 piece5_82))

end RefinedBMV.Phase7H.Newton.Sweep.R131_120
