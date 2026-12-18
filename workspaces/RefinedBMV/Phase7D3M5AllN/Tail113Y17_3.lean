import Tail113X17

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece17_64 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 64 67 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_67 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 67 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_70 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 70 73 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_73 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 73 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_76 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 76 79 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_79 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 79 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_82 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

theorem col17_3 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 64 83 :=
  (Range.join (Range.join piece17_64 (Range.join piece17_67 piece17_70)) (Range.join (Range.join piece17_73 piece17_76) (Range.join piece17_79 piece17_82)))

end RefinedBMV.Phase7H.Newton.Sweep.R113
