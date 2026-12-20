import Tail212_120X18

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece18_64 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 64 68 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

theorem col18_64 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 64 68 :=
  piece18_64

end RefinedBMV.Phase7H.Newton.Sweep.R212_120
