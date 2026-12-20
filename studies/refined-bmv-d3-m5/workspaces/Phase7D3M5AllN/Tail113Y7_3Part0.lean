import Tail113X7

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece7_64 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 64 67 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_67 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 67 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_70 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 70 73 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

theorem col7_3Part0 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 64 73 :=
  (Range.join piece7_64 (Range.join piece7_67 piece7_70))

end RefinedBMV.Phase7H.Newton.Sweep.R113
