import Tail212_120X11

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece11_4 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 4 10 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_10 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 10 16 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_16 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 16 22 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_22 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 22 28 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_28 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 28 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

theorem col11_4 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 4 34 :=
  (Range.join (Range.join piece11_4 piece11_10) (Range.join piece11_16 (Range.join piece11_22 piece11_28)))

end RefinedBMV.Phase7H.Newton.Sweep.R212_120
