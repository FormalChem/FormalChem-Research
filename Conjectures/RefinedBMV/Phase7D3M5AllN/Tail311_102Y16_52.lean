import Tail311_102X16

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece16_52 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 52 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

theorem col16_52 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 52 53 :=
  piece16_52

end RefinedBMV.Phase7H.Newton.Sweep.R311_102
