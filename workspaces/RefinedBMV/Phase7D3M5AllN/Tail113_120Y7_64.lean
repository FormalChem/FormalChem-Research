import Tail113_120X7

namespace RefinedBMV.Phase7H.Newton.Sweep.R113_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece7_64 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 64 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_70 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 70 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_76 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 76 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_82 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

theorem col7_64 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 64 83 :=
  (Range.join (Range.join piece7_64 piece7_70) (Range.join piece7_76 piece7_82))

end RefinedBMV.Phase7H.Newton.Sweep.R113_120
