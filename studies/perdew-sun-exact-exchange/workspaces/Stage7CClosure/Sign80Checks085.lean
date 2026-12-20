import Stage7CClosure.Sign80Data085

namespace Stage7C.Sign80.Lobatto.Band085
open Phase
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

private theorem checked0 : checks 33254840 38497720 16 cells0 = true := by decide +kernel

private theorem checked1 : checks 33254840 38497720 16 cells1 = true := by decide +kernel

private theorem checked2 : checks 33254840 38497720 16 cells2 = true := by decide +kernel

private theorem checked3 : checks 33254840 38497720 16 cells3 = true := by decide +kernel

private theorem checked4 : checks 33254840 38497720 16 cells4 = true := by decide +kernel

private theorem checked5 : checks 33254840 38497720 16 cells5 = true := by decide +kernel

private theorem checked6 : checks 33254840 38497720 16 cells6 = true := by decide +kernel

private theorem checked7 : checks 33254840 38497720 16 cells7 = true := by decide +kernel

theorem checked : checks 33254840 38497720 16 cells = true :=
  checks_append (checks_append (checks_append (checks_append (checks_append (checks_append (checks_append (checked0) checked1) checked2) checked3) checked4) checked5) checked6) checked7

end Stage7C.Sign80.Lobatto.Band085
