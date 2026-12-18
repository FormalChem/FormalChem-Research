import Tail113X5

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece5_44 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 44 47 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_47 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 47 50 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_50 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 50 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_53 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 53 56 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_56 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 56 59 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_59 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 59 62 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_62 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 62 64 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

theorem col5_2 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 44 64 :=
  (Range.join (Range.join piece5_44 (Range.join piece5_47 piece5_50)) (Range.join (Range.join piece5_53 piece5_56) (Range.join piece5_59 piece5_62)))

end RefinedBMV.Phase7H.Newton.Sweep.R113
