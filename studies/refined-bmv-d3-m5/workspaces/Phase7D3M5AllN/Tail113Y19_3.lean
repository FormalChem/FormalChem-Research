import Tail113X19

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece19_64 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 64 67 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_67 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 67 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_70 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 70 73 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_73 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 73 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_76 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 76 79 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_79 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 79 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

private theorem piece19_82 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p19) (by decide +kernel)

theorem col19_3 : Range (fun n => verifyColumn fmt ys exceptY p19 n = true) 64 83 :=
  (Range.join (Range.join piece19_64 (Range.join piece19_67 piece19_70)) (Range.join (Range.join piece19_73 piece19_76) (Range.join piece19_79 piece19_82)))

end RefinedBMV.Phase7H.Newton.Sweep.R113
