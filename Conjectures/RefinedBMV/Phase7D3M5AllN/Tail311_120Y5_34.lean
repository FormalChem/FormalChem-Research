import Tail311_120X5

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece5_34 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 34 40 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_40 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 40 46 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_46 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 46 52 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_52 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 52 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

theorem col5_34 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 34 53 :=
  (Range.join (Range.join piece5_34 piece5_40) (Range.join piece5_46 piece5_52))

end RefinedBMV.Phase7H.Newton.Sweep.R311_120
