import Tail122_210X10

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_210

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece10_4 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 4 14 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_14 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 14 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_24 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 24 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_34 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 34 44 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_44 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 44 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

theorem col10_4 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 4 53 :=
  (Range.join (Range.join piece10_4 piece10_14) (Range.join piece10_24 (Range.join piece10_34 piece10_44)))

end RefinedBMV.Phase7H.Newton.Sweep.R122_210
