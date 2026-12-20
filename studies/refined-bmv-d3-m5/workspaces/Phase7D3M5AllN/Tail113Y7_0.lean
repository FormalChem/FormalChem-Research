import Tail113X7

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece7_4 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 4 7 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_7 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 7 10 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_10 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 10 13 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_13 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 13 16 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_16 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 16 19 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_19 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 19 22 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_22 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 22 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

theorem col7_0 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 4 24 :=
  (Range.join (Range.join piece7_4 (Range.join piece7_7 piece7_10)) (Range.join (Range.join piece7_13 piece7_16) (Range.join piece7_19 piece7_22)))

end RefinedBMV.Phase7H.Newton.Sweep.R113
