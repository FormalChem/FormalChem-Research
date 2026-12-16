import Tail311_120X13

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece13_34 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 34 40 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p13) (by decide +kernel)

private theorem piece13_40 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 40 46 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p13) (by decide +kernel)

private theorem piece13_46 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 46 52 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p13) (by decide +kernel)

private theorem piece13_52 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 52 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p13) (by decide +kernel)

theorem col13_34 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 34 53 :=
  (Range.join (Range.join piece13_34 piece13_40) (Range.join piece13_46 piece13_52))

end RefinedBMV.Phase7H.Newton.Sweep.R311_120
