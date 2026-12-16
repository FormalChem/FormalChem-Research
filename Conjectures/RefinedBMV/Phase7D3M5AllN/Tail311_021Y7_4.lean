import Tail311_021X7

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_021

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece7_4 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 4 14 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_14 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 14 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_24 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 24 33 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

theorem col7_4 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 4 33 :=
  (Range.join piece7_4 (Range.join piece7_14 piece7_24))

end RefinedBMV.Phase7H.Newton.Sweep.R311_021
