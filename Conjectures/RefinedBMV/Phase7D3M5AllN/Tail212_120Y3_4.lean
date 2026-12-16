import Tail212_120X3

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece3_4 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 4 10 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_10 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 10 16 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_16 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 16 22 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_22 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 22 28 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_28 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 28 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

theorem col3_4 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 4 34 :=
  (Range.join (Range.join piece3_4 piece3_10) (Range.join piece3_16 (Range.join piece3_22 piece3_28)))

end RefinedBMV.Phase7H.Newton.Sweep.R212_120
