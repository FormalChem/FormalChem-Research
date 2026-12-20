import Stage7CClosure.Sign80Data079

namespace Stage7C.Sign80.Lobatto.Band079
open Phase
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

private theorem checked0 : checks 10710456 13331896 16 cells0 = true := by decide +kernel

private theorem checked1 : checks 10710456 13331896 16 cells1 = true := by decide +kernel

private theorem checked2 : checks 10710456 13331896 16 cells2 = true := by decide +kernel

private theorem checked3 : checks 10710456 13331896 16 cells3 = true := by decide +kernel

private theorem checked4 : checks 10710456 13331896 16 cells4 = true := by decide +kernel

private theorem checked5 : checks 10710456 13331896 16 cells5 = true := by decide +kernel

theorem checked : checks 10710456 13331896 16 cells = true :=
  checks_append (checks_append (checks_append (checks_append (checks_append (checked0) checked1) checked2) checked3) checked4) checked5

end Stage7C.Sign80.Lobatto.Band079
