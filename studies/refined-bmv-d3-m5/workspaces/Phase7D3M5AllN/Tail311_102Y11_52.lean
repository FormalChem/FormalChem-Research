import Tail311_102X11

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece11_52 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 52 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

theorem col11_52 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 52 53 :=
  piece11_52

end RefinedBMV.Phase7H.Newton.Sweep.R311_102
