import Tail221_120X15

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece15_64 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 64 68 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

theorem col15_64 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 64 68 :=
  piece15_64

end RefinedBMV.Phase7H.Newton.Sweep.R221_120
