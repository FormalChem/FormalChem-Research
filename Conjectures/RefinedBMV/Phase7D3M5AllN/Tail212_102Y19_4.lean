import Tail212_102X19

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece19_4 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 4 7 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_7 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 7 10 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_10 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 10 13 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_13 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 13 16 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_16 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 16 19 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_19 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 19 20 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

theorem col19_4 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 4 20 :=
  (Range.join (Range.join piece19_4 (Range.join piece19_7 piece19_10)) (Range.join piece19_13 (Range.join piece19_16 piece19_19)))

end RefinedBMV.Phase7H.Newton.Sweep.R212_102
