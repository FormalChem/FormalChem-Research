import Tail311_021X13

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_021

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece13_4 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 4 14 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p13) (by decide +kernel)

private theorem piece13_14 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 14 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p13) (by decide +kernel)

private theorem piece13_24 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 24 33 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p13) (by decide +kernel)

theorem col13_4 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 4 33 :=
  (Range.join piece13_4 (Range.join piece13_14 piece13_24))

end RefinedBMV.Phase7H.Newton.Sweep.R311_021
