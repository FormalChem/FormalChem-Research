import Tail221_120X17

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece17_4 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 4 10 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_10 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 10 16 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_16 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 16 22 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_22 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 22 28 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_28 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 28 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

theorem col17_4 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 4 34 :=
  (Range.join (Range.join piece17_4 piece17_10) (Range.join piece17_16 (Range.join piece17_22 piece17_28)))

end RefinedBMV.Phase7H.Newton.Sweep.R221_120
