import Tail221_102X11

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece11_52 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 52 55 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_55 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 55 58 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_58 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 58 61 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_61 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 61 64 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_64 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 64 67 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

private theorem piece11_67 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 67 68 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p11) (by decide +kernel)

theorem col11_52 : Range (fun n => verifyColumn fmt ys exceptY p11 n = true) 52 68 :=
  (Range.join (Range.join piece11_52 (Range.join piece11_55 piece11_58)) (Range.join piece11_61 (Range.join piece11_64 piece11_67)))

end RefinedBMV.Phase7H.Newton.Sweep.R221_102
