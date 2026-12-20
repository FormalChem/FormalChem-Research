import Tail113X6

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece6_64 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 64 67 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_67 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 67 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_70 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 70 73 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_73 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 73 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_76 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 76 79 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_79 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 79 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_82 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

theorem col6_3 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 64 83 :=
  (Range.join (Range.join piece6_64 (Range.join piece6_67 piece6_70)) (Range.join (Range.join piece6_73 piece6_76) (Range.join piece6_79 piece6_82)))

end RefinedBMV.Phase7H.Newton.Sweep.R113
