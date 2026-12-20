import Tail113_120X18

namespace RefinedBMV.Phase7H.Newton.Sweep.R113_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece18_64 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 64 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_70 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 70 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_76 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 76 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_82 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

theorem col18_64 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 64 83 :=
  (Range.join (Range.join piece18_64 piece18_70) (Range.join piece18_76 piece18_82))

end RefinedBMV.Phase7H.Newton.Sweep.R113_120
