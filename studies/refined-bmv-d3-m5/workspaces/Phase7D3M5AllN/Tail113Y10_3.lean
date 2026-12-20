import Tail113X10

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece10_64 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 64 67 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_67 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 67 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_70 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 70 73 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_73 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 73 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_76 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 76 79 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_79 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 79 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

private theorem piece10_82 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p10) (by decide +kernel)

theorem col10_3 : Range (fun n => verifyColumn fmt ys exceptY p10 n = true) 64 83 :=
  (Range.join (Range.join piece10_64 (Range.join piece10_67 piece10_70)) (Range.join (Range.join piece10_73 piece10_76) (Range.join piece10_79 piece10_82)))

end RefinedBMV.Phase7H.Newton.Sweep.R113
