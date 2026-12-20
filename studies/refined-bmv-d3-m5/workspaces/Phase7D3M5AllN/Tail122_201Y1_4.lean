import Tail122_201X1

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_201

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece1_4 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 4 14 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

private theorem piece1_14 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 14 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

private theorem piece1_24 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 24 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

private theorem piece1_34 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 34 44 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

private theorem piece1_44 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 44 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p1) (by decide +kernel)

theorem col1_4 : Range (fun n => verifyColumn fmt ys exceptY p1 n = true) 4 53 :=
  (Range.join (Range.join piece1_4 piece1_14) (Range.join piece1_24 (Range.join piece1_34 piece1_44)))

end RefinedBMV.Phase7H.Newton.Sweep.R122_201
