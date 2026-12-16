import Tail212_120X6

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece6_64 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 64 68 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

theorem col6_64 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 64 68 :=
  piece6_64

end RefinedBMV.Phase7H.Newton.Sweep.R212_120
