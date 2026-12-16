import Tail113X11

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece11_64 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 64 67 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_67 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 67 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_70 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 70 73 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

theorem col11_3Part0 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 64 73 :=
  (Range.join piece11_64 (Range.join piece11_67 piece11_70))

end RefinedBMV.Phase7H.Newton.Sweep.R113
