import Tail221_120X9

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece9_64 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 64 68 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

theorem col9_64 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 64 68 :=
  piece9_64

end RefinedBMV.Phase7H.Newton.Sweep.R221_120
