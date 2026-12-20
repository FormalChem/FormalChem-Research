import Tail131_102X0

namespace RefinedBMV.Phase7H.Newton.Sweep.R131_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece0_68 : Range (fun n => verifyColumn fmt ys exceptY p0 n = true) 68 71 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p0) (by decide +kernel)

private theorem piece0_71 : Range (fun n => verifyColumn fmt ys exceptY p0 n = true) 71 74 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p0) (by decide +kernel)

private theorem piece0_74 : Range (fun n => verifyColumn fmt ys exceptY p0 n = true) 74 77 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p0) (by decide +kernel)

private theorem piece0_77 : Range (fun n => verifyColumn fmt ys exceptY p0 n = true) 77 80 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p0) (by decide +kernel)

private theorem piece0_80 : Range (fun n => verifyColumn fmt ys exceptY p0 n = true) 80 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p0) (by decide +kernel)

theorem col0_68 : Range (fun n => verifyColumn fmt ys exceptY p0 n = true) 68 83 :=
  (Range.join (Range.join piece0_68 piece0_71) (Range.join piece0_74 (Range.join piece0_77 piece0_80)))

end RefinedBMV.Phase7H.Newton.Sweep.R131_102
