import Tail122_120X16

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece16_64 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 64 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_70 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 70 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_76 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 76 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_82 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

theorem col16_64 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 64 83 :=
  (Range.join (Range.join piece16_64 piece16_70) (Range.join piece16_76 piece16_82))

end RefinedBMV.Phase7H.Newton.Sweep.R122_120
