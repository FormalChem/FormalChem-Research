import Tail113_120X11

namespace RefinedBMV.Phase7H.Newton.Sweep.R113_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece11_34 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 34 40 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_40 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 40 46 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_46 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 46 52 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_52 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 52 58 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_58 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 58 64 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

theorem col11_34 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 34 64 :=
  (Range.join (Range.join piece11_34 piece11_40) (Range.join piece11_46 (Range.join piece11_52 piece11_58)))

end RefinedBMV.Phase7H.Newton.Sweep.R113_120
