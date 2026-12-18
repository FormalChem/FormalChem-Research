import Tail212_102X18

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece18_36 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 36 39 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_39 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 39 42 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_42 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 42 45 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_45 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 45 48 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_48 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 48 51 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_51 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 51 52 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

theorem col18_36 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 36 52 :=
  (Range.join (Range.join piece18_36 (Range.join piece18_39 piece18_42)) (Range.join piece18_45 (Range.join piece18_48 piece18_51)))

end RefinedBMV.Phase7H.Newton.Sweep.R212_102
