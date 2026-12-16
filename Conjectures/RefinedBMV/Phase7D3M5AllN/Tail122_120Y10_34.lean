import Tail122_120X10

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece10_34 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 34 40 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_40 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 40 46 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_46 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 46 52 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_52 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 52 58 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_58 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 58 64 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

theorem col10_34 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 34 64 :=
  (Range.join (Range.join piece10_34 piece10_40) (Range.join piece10_46 (Range.join piece10_52 piece10_58)))

end RefinedBMV.Phase7H.Newton.Sweep.R122_120
