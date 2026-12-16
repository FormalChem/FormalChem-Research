import Tail311_120X18

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece18_4 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 4 10 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_10 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 10 16 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_16 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 16 22 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_22 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 22 28 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_28 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 28 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

theorem col18_4 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 4 34 :=
  (Range.join (Range.join piece18_4 piece18_10) (Range.join piece18_16 (Range.join piece18_22 piece18_28)))

end RefinedBMV.Phase7H.Newton.Sweep.R311_120
