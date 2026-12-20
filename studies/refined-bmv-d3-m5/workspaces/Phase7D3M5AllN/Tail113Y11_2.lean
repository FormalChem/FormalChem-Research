import Tail113X11

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece11_44 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 44 47 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_47 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 47 50 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_50 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 50 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_53 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 53 56 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_56 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 56 59 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_59 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 59 62 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_62 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 62 64 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

theorem col11_2 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 44 64 :=
  (Range.join (Range.join piece11_44 (Range.join piece11_47 piece11_50)) (Range.join (Range.join piece11_53 piece11_56) (Range.join piece11_59 piece11_62)))

end RefinedBMV.Phase7H.Newton.Sweep.R113
