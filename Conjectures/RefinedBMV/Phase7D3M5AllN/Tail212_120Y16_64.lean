import Tail212_120X16

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece16_64 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 64 68 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

theorem col16_64 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 64 68 :=
  piece16_64

end RefinedBMV.Phase7H.Newton.Sweep.R212_120
