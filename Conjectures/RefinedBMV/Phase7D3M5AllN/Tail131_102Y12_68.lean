import Tail131_102X12

namespace RefinedBMV.Phase7H.Newton.Sweep.R131_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece12_68 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 68 71 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_71 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 71 74 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_74 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 74 77 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_77 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 77 80 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

private theorem piece12_80 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 80 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p12) (by decide +kernel)

theorem col12_68 : Range (fun n => verifyColumn fmt ys exceptY p12 n = true) 68 83 :=
  (Range.join (Range.join piece12_68 piece12_71) (Range.join piece12_74 (Range.join piece12_77 piece12_80)))

end RefinedBMV.Phase7H.Newton.Sweep.R131_102
