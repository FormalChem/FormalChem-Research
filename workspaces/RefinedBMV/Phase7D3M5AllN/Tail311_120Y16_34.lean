import Tail311_120X16

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece16_34 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 34 40 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_40 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 40 46 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_46 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 46 52 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_52 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 52 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

theorem col16_34 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 34 53 :=
  (Range.join (Range.join piece16_34 piece16_40) (Range.join piece16_46 piece16_52))

end RefinedBMV.Phase7H.Newton.Sweep.R311_120
