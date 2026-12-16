import Tail131_120X5

namespace RefinedBMV.Phase7H.Newton.Sweep.R131_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece5_4 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 4 10 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_10 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 10 16 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_16 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 16 22 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_22 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 22 28 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_28 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 28 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

theorem col5_4 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 4 34 :=
  (Range.join (Range.join piece5_4 piece5_10) (Range.join piece5_16 (Range.join piece5_22 piece5_28)))

end RefinedBMV.Phase7H.Newton.Sweep.R131_120
