import Tail221_120X8

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece8_64 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 64 68 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p8) (by decide +kernel)

theorem col8_64 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 64 68 :=
  piece8_64

end RefinedBMV.Phase7H.Newton.Sweep.R221_120
