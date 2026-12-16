import Tail311_102X7

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece7_36 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 36 39 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_39 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 39 42 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_42 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 42 45 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_45 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 45 48 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_48 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 48 51 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_51 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 51 52 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

theorem col7_36 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 36 52 :=
  (Range.join (Range.join piece7_36 (Range.join piece7_39 piece7_42)) (Range.join piece7_45 (Range.join piece7_48 piece7_51)))

end RefinedBMV.Phase7H.Newton.Sweep.R311_102
