import Tail131_201X16

namespace RefinedBMV.Phase7H.Newton.Sweep.R131_201

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece16_4 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 4 14 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_14 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 14 24 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_24 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 24 34 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_34 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 34 44 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

private theorem piece16_44 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 44 53 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p16) (by decide +kernel)

theorem col16_4 : Range (fun n => verifyColumn fmt ys exceptY p16 n = true) 4 53 :=
  (Range.join (Range.join piece16_4 piece16_14) (Range.join piece16_24 (Range.join piece16_34 piece16_44)))

end RefinedBMV.Phase7H.Newton.Sweep.R131_201
