import Tail212_120X19

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece19_34 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 34 40 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_40 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 40 46 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_46 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 46 52 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_52 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 52 58 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_58 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 58 64 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

theorem col19_34 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 34 64 :=
  (Range.join (Range.join piece19_34 piece19_40) (Range.join piece19_46 (Range.join piece19_52 piece19_58)))

end RefinedBMV.Phase7H.Newton.Sweep.R212_120
