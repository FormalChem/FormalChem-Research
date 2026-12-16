import Tail311_102X19

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece19_20 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 20 23 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_23 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 23 26 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_26 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 26 29 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_29 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 29 32 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_32 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 32 35 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_35 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 35 36 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

theorem col19_20 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 20 36 :=
  (Range.join (Range.join piece19_20 (Range.join piece19_23 piece19_26)) (Range.join piece19_29 (Range.join piece19_32 piece19_35)))

end RefinedBMV.Phase7H.Newton.Sweep.R311_102
