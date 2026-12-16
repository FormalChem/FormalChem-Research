import Tail212_102X18

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece18_20 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 20 23 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_23 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 23 26 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_26 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 26 29 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_29 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 29 32 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_32 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 32 35 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_35 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 35 36 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

theorem col18_20 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 20 36 :=
  (Range.join (Range.join piece18_20 (Range.join piece18_23 piece18_26)) (Range.join piece18_29 (Range.join piece18_32 piece18_35)))

end RefinedBMV.Phase7H.Newton.Sweep.R212_102
