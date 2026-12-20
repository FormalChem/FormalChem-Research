import Stage7CClosure.Sign80Data074

namespace Stage7C.Sign80.Lobatto.Band074
open Phase
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

private theorem checked0 : checks 4156856 4812216 12 cells0 = true := by decide +kernel

private theorem checked1 : checks 4156856 4812216 12 cells1 = true := by decide +kernel

private theorem checked2 : checks 4156856 4812216 12 cells2 = true := by decide +kernel

private theorem checked3 : checks 4156856 4812216 12 cells3 = true := by decide +kernel

private theorem checked4 : checks 4156856 4812216 12 cells4 = true := by decide +kernel

theorem checked : checks 4156856 4812216 12 cells = true :=
  checks_append (checks_append (checks_append (checks_append (checked0) checked1) checked2) checked3) checked4

end Stage7C.Sign80.Lobatto.Band074
