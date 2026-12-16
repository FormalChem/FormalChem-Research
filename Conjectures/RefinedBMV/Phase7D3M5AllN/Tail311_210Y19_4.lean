import Tail311_210X19

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_210

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece19_4 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 4 14 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_14 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 14 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_24 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 24 33 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

theorem col19_4 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 4 33 :=
  (Range.join piece19_4 (Range.join piece19_14 piece19_24))

end RefinedBMV.Phase7H.Newton.Sweep.R311_210
