import Tail212_120X4

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece4_64 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 64 68 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

theorem col4_64 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 64 68 :=
  piece4_64

end RefinedBMV.Phase7H.Newton.Sweep.R212_120
