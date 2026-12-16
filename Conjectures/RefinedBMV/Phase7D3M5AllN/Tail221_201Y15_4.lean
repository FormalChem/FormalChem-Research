import Tail221_201X15

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_201

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece15_4 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 4 14 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_14 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 14 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_24 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 24 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_34 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 34 43 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

theorem col15_4 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 4 43 :=
  (Range.join (Range.join piece15_4 piece15_14) (Range.join piece15_24 piece15_34))

end RefinedBMV.Phase7H.Newton.Sweep.R221_201
