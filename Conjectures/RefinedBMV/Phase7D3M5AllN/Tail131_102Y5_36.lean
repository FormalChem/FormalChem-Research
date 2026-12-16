import Tail131_102X5

namespace RefinedBMV.Phase7H.Newton.Sweep.R131_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece5_36 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 36 39 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_39 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 39 42 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_42 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 42 45 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_45 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 45 48 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_48 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 48 51 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_51 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 51 52 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

theorem col5_36 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 36 52 :=
  (Range.join (Range.join piece5_36 (Range.join piece5_39 piece5_42)) (Range.join piece5_45 (Range.join piece5_48 piece5_51)))

end RefinedBMV.Phase7H.Newton.Sweep.R131_102
