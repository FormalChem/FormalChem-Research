import Tail311_102X7

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece7_20 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 20 23 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_23 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 23 26 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_26 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 26 29 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_29 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 29 32 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_32 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 32 35 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_35 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 35 36 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

theorem col7_20 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 20 36 :=
  (Range.join (Range.join piece7_20 (Range.join piece7_23 piece7_26)) (Range.join piece7_29 (Range.join piece7_32 piece7_35)))

end RefinedBMV.Phase7H.Newton.Sweep.R311_102
