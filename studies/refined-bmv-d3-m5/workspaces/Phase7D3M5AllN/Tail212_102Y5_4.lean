import Tail212_102X5

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece5_4 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 4 7 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_7 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 7 10 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_10 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 10 13 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_13 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 13 16 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_16 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 16 19 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_19 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 19 20 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

theorem col5_4 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 4 20 :=
  (Range.join (Range.join piece5_4 (Range.join piece5_7 piece5_10)) (Range.join piece5_13 (Range.join piece5_16 piece5_19)))

end RefinedBMV.Phase7H.Newton.Sweep.R212_102
