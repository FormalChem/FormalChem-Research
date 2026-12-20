import Tail122_102X6

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece6_68 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 68 71 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_71 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 71 74 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_74 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 74 77 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_77 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 77 80 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

private theorem piece6_80 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 80 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p6) (by decide +kernel)

theorem col6_68 : Range (fun n => verifyColumn fmt ys exceptY p6 n = true) 68 83 :=
  (Range.join (Range.join piece6_68 piece6_71) (Range.join piece6_74 (Range.join piece6_77 piece6_80)))

end RefinedBMV.Phase7H.Newton.Sweep.R122_102
