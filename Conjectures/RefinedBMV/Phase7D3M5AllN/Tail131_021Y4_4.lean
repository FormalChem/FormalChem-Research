import Tail131_021X4

namespace RefinedBMV.Phase7H.Newton.Sweep.R131_021

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece4_4 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 4 14 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

private theorem piece4_14 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 14 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

private theorem piece4_24 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 24 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

private theorem piece4_34 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 34 44 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

private theorem piece4_44 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 44 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

theorem col4_4 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 4 53 :=
  (Range.join (Range.join piece4_4 piece4_14) (Range.join piece4_24 (Range.join piece4_34 piece4_44)))

end RefinedBMV.Phase7H.Newton.Sweep.R131_021
