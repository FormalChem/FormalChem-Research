import Tail311_102X19

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece19_36 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 36 39 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_39 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 39 42 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_42 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 42 45 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_45 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 45 48 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_48 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 48 51 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_51 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 51 52 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

theorem col19_36 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 36 52 :=
  (Range.join (Range.join piece19_36 (Range.join piece19_39 piece19_42)) (Range.join piece19_45 (Range.join piece19_48 piece19_51)))

end RefinedBMV.Phase7H.Newton.Sweep.R311_102
