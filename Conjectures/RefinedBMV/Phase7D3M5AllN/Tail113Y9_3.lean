import Tail113X9

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece9_64 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 64 67 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_67 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 67 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_70 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 70 73 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_73 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 73 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_76 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 76 79 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_79 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 79 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

private theorem piece9_82 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p9) (by decide +kernel)

theorem col9_3 : Range (fun n => verifyColumn fmt ys exceptY p9 n = true) 64 83 :=
  (Range.join (Range.join piece9_64 (Range.join piece9_67 piece9_70)) (Range.join (Range.join piece9_73 piece9_76) (Range.join piece9_79 piece9_82)))

end RefinedBMV.Phase7H.Newton.Sweep.R113
