import Tail221_120X12

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece12_64 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 64 68 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

theorem col12_64 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 64 68 :=
  piece12_64

end RefinedBMV.Phase7H.Newton.Sweep.R221_120
