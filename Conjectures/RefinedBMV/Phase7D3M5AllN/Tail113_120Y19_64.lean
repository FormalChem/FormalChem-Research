import Tail113_120X19

namespace RefinedBMV.Phase7H.Newton.Sweep.R113_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece19_64 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 64 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_70 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 70 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_76 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 76 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_82 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

theorem col19_64 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 64 83 :=
  (Range.join (Range.join piece19_64 piece19_70) (Range.join piece19_76 piece19_82))

end RefinedBMV.Phase7H.Newton.Sweep.R113_120
