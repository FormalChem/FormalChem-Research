import Tail113X15

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece15_44 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 44 47 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_47 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 47 50 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_50 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 50 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_53 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 53 56 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_56 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 56 59 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_59 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 59 62 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

private theorem piece15_62 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 62 64 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p15) (by decide +kernel)

theorem col15_2 : Range (fun n => verifyColumn fmt ys exceptY p15 n = true) 44 64 :=
  (Range.join (Range.join piece15_44 (Range.join piece15_47 piece15_50)) (Range.join (Range.join piece15_53 piece15_56) (Range.join piece15_59 piece15_62)))

end RefinedBMV.Phase7H.Newton.Sweep.R113
