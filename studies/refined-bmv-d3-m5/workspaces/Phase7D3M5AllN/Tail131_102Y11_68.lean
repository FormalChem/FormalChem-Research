import Tail131_102X11

namespace RefinedBMV.Phase7H.Newton.Sweep.R131_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece11_68 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 68 71 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_71 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 71 74 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_74 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 74 77 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_77 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 77 80 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_80 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 80 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

theorem col11_68 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 68 83 :=
  (Range.join (Range.join piece11_68 piece11_71) (Range.join piece11_74 (Range.join piece11_77 piece11_80)))

end RefinedBMV.Phase7H.Newton.Sweep.R131_102
