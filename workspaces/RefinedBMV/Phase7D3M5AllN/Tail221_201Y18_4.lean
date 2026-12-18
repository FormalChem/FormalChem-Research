import Tail221_201X18

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_201

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece18_4 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 4 14 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_14 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 14 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_24 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 24 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_34 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 34 43 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

theorem col18_4 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 4 43 :=
  (Range.join (Range.join piece18_4 piece18_14) (Range.join piece18_24 piece18_34))

end RefinedBMV.Phase7H.Newton.Sweep.R221_201
