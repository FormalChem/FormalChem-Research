import Tail113X18

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece18_44 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 44 47 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_47 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 47 50 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_50 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 50 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_53 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 53 56 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_56 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 56 59 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_59 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 59 62 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

private theorem piece18_62 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 62 64 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p18) (by decide +kernel)

theorem col18_2 : Range (fun n => verifyColumn fmt ys exceptY p18 n = true) 44 64 :=
  (Range.join (Range.join piece18_44 (Range.join piece18_47 piece18_50)) (Range.join (Range.join piece18_53 piece18_56) (Range.join piece18_59 piece18_62)))

end RefinedBMV.Phase7H.Newton.Sweep.R113
