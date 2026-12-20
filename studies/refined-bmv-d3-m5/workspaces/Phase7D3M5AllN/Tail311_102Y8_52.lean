import Tail311_102X8

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece8_52 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 52 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p8) (by decide +kernel)

theorem col8_52 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 52 53 :=
  piece8_52

end RefinedBMV.Phase7H.Newton.Sweep.R311_102
