import Tail122_102X4

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece4_68 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 68 71 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

private theorem piece4_71 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 71 74 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

private theorem piece4_74 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 74 77 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

private theorem piece4_77 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 77 80 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

private theorem piece4_80 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 80 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p4) (by decide +kernel)

theorem col4_68 : Range (fun n => verifyColumn fmt ys exceptY p4 n = true) 68 83 :=
  (Range.join (Range.join piece4_68 piece4_71) (Range.join piece4_74 (Range.join piece4_77 piece4_80)))

end RefinedBMV.Phase7H.Newton.Sweep.R122_102
