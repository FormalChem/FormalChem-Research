import Tail113X18

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece18_64 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 64 67 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_67 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 67 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_70 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 70 73 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_73 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 73 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_76 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 76 79 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_79 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 79 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_82 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

theorem col18_3 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 64 83 :=
  (Range.join (Range.join piece18_64 (Range.join piece18_67 piece18_70)) (Range.join (Range.join piece18_73 piece18_76) (Range.join piece18_79 piece18_82)))

end RefinedBMV.Phase7H.Newton.Sweep.R113
