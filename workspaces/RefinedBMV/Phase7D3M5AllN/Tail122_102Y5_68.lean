import Tail122_102X5

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_102

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

private theorem piece5_68 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 68 71 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_71 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 71 74 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_74 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 74 77 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_77 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 77 80 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

private theorem piece5_80 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 80 83 :=
  Range.of_all (p := verifyColumn fmt ys exceptY p5) (by decide +kernel)

theorem col5_68 : Range (fun n => verifyColumn fmt ys exceptY p5 n = true) 68 83 :=
  (Range.join (Range.join piece5_68 piece5_71) (Range.join piece5_74 (Range.join piece5_77 piece5_80)))

end RefinedBMV.Phase7H.Newton.Sweep.R122_102
