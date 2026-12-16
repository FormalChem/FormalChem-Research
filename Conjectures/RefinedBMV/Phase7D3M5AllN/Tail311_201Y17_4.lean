import Tail311_201X17

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_201

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece17_4 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 4 14 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_14 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 14 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_24 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 24 33 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

theorem col17_4 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 4 33 :=
  (Range.join piece17_4 (Range.join piece17_14 piece17_24))

end RefinedBMV.Phase7H.Newton.Sweep.R311_201
