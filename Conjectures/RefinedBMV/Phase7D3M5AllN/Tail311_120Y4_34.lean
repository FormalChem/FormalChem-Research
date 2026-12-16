import Tail311_120X4

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece4_34 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 34 40 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

private theorem piece4_40 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 40 46 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

private theorem piece4_46 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 46 52 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

private theorem piece4_52 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 52 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

theorem col4_34 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 34 53 :=
  (Range.join (Range.join piece4_34 piece4_40) (Range.join piece4_46 piece4_52))

end RefinedBMV.Phase7H.Newton.Sweep.R311_120
