import Tail122_120X15

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece15_34 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 34 40 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_40 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 40 46 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_46 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 46 52 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_52 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 52 58 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_58 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 58 64 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

theorem col15_34 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 34 64 :=
  (Range.join (Range.join piece15_34 piece15_40) (Range.join piece15_46 (Range.join piece15_52 piece15_58)))

end RefinedBMV.Phase7H.Newton.Sweep.R122_120
