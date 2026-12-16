import Tail131_201X7

namespace RefinedBMV.Phase7H.Newton.Sweep.R131_201

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece7_4 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 4 14 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_14 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 14 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_24 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 24 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_34 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 34 44 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

private theorem piece7_44 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 44 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p7) (by decide +kernel)

theorem col7_4 : Range (fun n => verifyColumn fmt ys exceptY p7 n = true) 4 53 :=
  (Range.join (Range.join piece7_4 piece7_14) (Range.join piece7_24 (Range.join piece7_34 piece7_44)))

end RefinedBMV.Phase7H.Newton.Sweep.R131_201
