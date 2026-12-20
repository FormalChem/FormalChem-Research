import Tail113_210X11

namespace RefinedBMV.Phase7H.Newton.Sweep.R113_210

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece11_4 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 4 14 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_14 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 14 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_24 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 24 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_34 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 34 44 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_44 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 44 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

theorem col11_4 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 4 53 :=
  (Range.join (Range.join piece11_4 piece11_14) (Range.join piece11_24 (Range.join piece11_34 piece11_44)))

end RefinedBMV.Phase7H.Newton.Sweep.R113_210
