import Tail131_120X8

namespace RefinedBMV.Phase7H.Newton.Sweep.R131_120

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece8_64 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 64 70 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p8) (by decide +kernel)

private theorem piece8_70 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 70 76 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p8) (by decide +kernel)

private theorem piece8_76 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 76 82 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p8) (by decide +kernel)

private theorem piece8_82 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 82 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p8) (by decide +kernel)

theorem col8_64 : Range (fun n => verifyColumn fmt ys exceptY p8 n = true) 64 83 :=
  (Range.join (Range.join piece8_64 piece8_70) (Range.join piece8_76 piece8_82))

end RefinedBMV.Phase7H.Newton.Sweep.R131_120
