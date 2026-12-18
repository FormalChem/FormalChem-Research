import Tail122_102X2

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece2_68 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 68 71 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_71 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 71 74 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_74 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 74 77 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_77 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 77 80 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

private theorem piece2_80 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 80 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p2) (by decide +kernel)

theorem col2_68 : Range (fun n => verifyColumn fmt ys exceptY p2 n = true) 68 83 :=
  (Range.join (Range.join piece2_68 piece2_71) (Range.join piece2_74 (Range.join piece2_77 piece2_80)))

end RefinedBMV.Phase7H.Newton.Sweep.R122_102
