import Tail113X14

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece14_64 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 64 67 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_67 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 67 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_70 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 70 73 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_73 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 73 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_76 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 76 79 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_79 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 79 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_82 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

theorem col14_3 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 64 83 :=
  (Range.join (Range.join piece14_64 (Range.join piece14_67 piece14_70)) (Range.join (Range.join piece14_73 piece14_76) (Range.join piece14_79 piece14_82)))

end RefinedBMV.Phase7H.Newton.Sweep.R113
