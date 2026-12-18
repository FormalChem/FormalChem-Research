import Tail122_102X17

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece17_68 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 68 71 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_71 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 71 74 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_74 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 74 77 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_77 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 77 80 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

private theorem piece17_80 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 80 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p17) (by decide +kernel)

theorem col17_68 : Range (fun n => verifyColumn fmt ys exceptY p17 n = true) 68 83 :=
  (Range.join (Range.join piece17_68 piece17_71) (Range.join piece17_74 (Range.join piece17_77 piece17_80)))

end RefinedBMV.Phase7H.Newton.Sweep.R122_102
