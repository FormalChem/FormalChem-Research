import Tail311_120X9

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece9_34 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 34 40 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_40 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 40 46 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_46 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 46 52 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_52 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 52 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

theorem col9_34 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 34 53 :=
  (Range.join (Range.join piece9_34 piece9_40) (Range.join piece9_46 piece9_52))

end RefinedBMV.Phase7H.Newton.Sweep.R311_120
