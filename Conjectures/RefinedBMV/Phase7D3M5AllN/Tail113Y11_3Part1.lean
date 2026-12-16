import Tail113X11

namespace RefinedBMV.Phase7H.Newton.Sweep.R113
set_option maxRecDepth 30000
set_option maxHeartbeats 60000000
set_option Elab.async false

private theorem piece11_73 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 73 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_76 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 76 79 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_79 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 79 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

theorem col11_3Part1 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 73 82 :=
  (Range.join piece11_73 (Range.join piece11_76 piece11_79))

end RefinedBMV.Phase7H.Newton.Sweep.R113
