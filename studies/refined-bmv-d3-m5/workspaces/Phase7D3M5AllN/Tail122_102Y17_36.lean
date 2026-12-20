import Tail122_102X17

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece17_36 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 36 39 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_39 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 39 42 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_42 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 42 45 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_45 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 45 48 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_48 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 48 51 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_51 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 51 52 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

theorem col17_36 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 36 52 :=
  (Range.join (Range.join piece17_36 (Range.join piece17_39 piece17_42)) (Range.join piece17_45 (Range.join piece17_48 piece17_51)))

end RefinedBMV.Phase7H.Newton.Sweep.R122_102
