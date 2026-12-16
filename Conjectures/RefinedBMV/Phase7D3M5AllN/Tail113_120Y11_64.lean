import Tail113_120X11

namespace RefinedBMV.Phase7H.Newton.Sweep.R113_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece11_64 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 64 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_70 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 70 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_76 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 76 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_82 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

theorem col11_64 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 64 83 :=
  (Range.join (Range.join piece11_64 piece11_70) (Range.join piece11_76 piece11_82))

end RefinedBMV.Phase7H.Newton.Sweep.R113_120
