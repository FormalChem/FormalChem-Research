import Tail311_102X13

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece13_52 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 52 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p13) (by decide +kernel)

theorem col13_52 : Range (fun n => verifyColumn fmt ys exceptY p13 n = true) 52 53 :=
  piece13_52

end RefinedBMV.Phase7H.Newton.Sweep.R311_102
