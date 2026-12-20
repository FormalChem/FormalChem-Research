import Tail122_120X17

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece17_34 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 34 40 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_40 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 40 46 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_46 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 46 52 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_52 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 52 58 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_58 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 58 64 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

theorem col17_34 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 34 64 :=
  (Range.join (Range.join piece17_34 piece17_40) (Range.join piece17_46 (Range.join piece17_52 piece17_58)))

end RefinedBMV.Phase7H.Newton.Sweep.R122_120
