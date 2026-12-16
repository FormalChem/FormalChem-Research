import Tail122_102X17

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece17_20 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 20 23 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_23 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 23 26 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_26 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 26 29 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_29 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 29 32 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_32 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 32 35 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_35 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 35 36 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

theorem col17_20 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 20 36 :=
  (Range.join (Range.join piece17_20 (Range.join piece17_23 piece17_26)) (Range.join piece17_29 (Range.join piece17_32 piece17_35)))

end RefinedBMV.Phase7H.Newton.Sweep.R122_102
