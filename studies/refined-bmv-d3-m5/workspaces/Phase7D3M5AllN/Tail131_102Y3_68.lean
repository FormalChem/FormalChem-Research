import Tail131_102X3

namespace RefinedBMV.Phase7H.Newton.Sweep.R131_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece3_68 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 68 71 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_71 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 71 74 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_74 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 74 77 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_77 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 77 80 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

private theorem piece3_80 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 80 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p3) (by decide +kernel)

theorem col3_68 : Range (fun n => verifyColumn fmt ys exceptY p3 n = true) 68 83 :=
  (Range.join (Range.join piece3_68 piece3_71) (Range.join piece3_74 (Range.join piece3_77 piece3_80)))

end RefinedBMV.Phase7H.Newton.Sweep.R131_102
