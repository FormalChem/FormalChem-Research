import Tail113X5

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece5_64 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 64 67 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_67 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 67 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_70 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 70 73 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_73 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 73 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_76 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 76 79 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_79 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 79 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_82 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

theorem col5_3 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 64 83 :=
  (Range.join (Range.join piece5_64 (Range.join piece5_67 piece5_70)) (Range.join (Range.join piece5_73 piece5_76) (Range.join piece5_79 piece5_82)))

end RefinedBMV.Phase7H.Newton.Sweep.R113
