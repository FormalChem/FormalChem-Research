import Tail131_210X14

namespace RefinedBMV.Phase7H.Newton.Sweep.R131_210

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece14_4 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 4 14 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_14 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 14 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_24 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 24 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_34 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 34 44 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

private theorem piece14_44 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 44 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p14) (by decide +kernel)

theorem col14_4 : Range (fun n => verifyColumn fmt ys exceptY p14 n = true) 4 53 :=
  (Range.join (Range.join piece14_4 piece14_14) (Range.join piece14_24 (Range.join piece14_34 piece14_44)))

end RefinedBMV.Phase7H.Newton.Sweep.R131_210
