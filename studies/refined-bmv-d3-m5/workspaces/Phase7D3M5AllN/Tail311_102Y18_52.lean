import Tail311_102X18

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece18_52 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 52 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

theorem col18_52 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 52 53 :=
  piece18_52

end RefinedBMV.Phase7H.Newton.Sweep.R311_102
