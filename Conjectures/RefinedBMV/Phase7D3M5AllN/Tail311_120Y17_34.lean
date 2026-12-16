import Tail311_120X17

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece17_34 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 34 40 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_40 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 40 46 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_46 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 46 52 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_52 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 52 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

theorem col17_34 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 34 53 :=
  (Range.join (Range.join piece17_34 piece17_40) (Range.join piece17_46 piece17_52))

end RefinedBMV.Phase7H.Newton.Sweep.R311_120
