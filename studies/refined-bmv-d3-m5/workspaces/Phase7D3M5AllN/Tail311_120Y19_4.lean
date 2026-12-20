import Tail311_120X19

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece19_4 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 4 10 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_10 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 10 16 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_16 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 16 22 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_22 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 22 28 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_28 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 28 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

theorem col19_4 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 4 34 :=
  (Range.join (Range.join piece19_4 piece19_10) (Range.join piece19_16 (Range.join piece19_22 piece19_28)))

end RefinedBMV.Phase7H.Newton.Sweep.R311_120
