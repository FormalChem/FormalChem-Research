import Tail113X5

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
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

private theorem piece5_19 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 19 22 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_22 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 22 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

theorem col5_0 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 4 24 :=
  (Range.join (Range.join piece5_4 (Range.join piece5_7 piece5_10)) (Range.join (Range.join piece5_13 piece5_16) (Range.join piece5_19 piece5_22)))

end RefinedBMV.Phase7H.Newton.Sweep.R113
