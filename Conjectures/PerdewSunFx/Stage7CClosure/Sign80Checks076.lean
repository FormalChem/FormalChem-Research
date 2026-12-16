import Stage7CClosure.Sign80Data076

namespace Stage7C.Sign80.Lobatto.Band076
open Phase
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

private theorem checked0 : checks 5991864 7302584 14 cells0 = true := by decide +kernel

private theorem checked1 : checks 5991864 7302584 14 cells1 = true := by decide +kernel

private theorem checked2 : checks 5991864 7302584 14 cells2 = true := by decide +kernel

private theorem checked3 : checks 5991864 7302584 14 cells3 = true := by decide +kernel

private theorem checked4 : checks 5991864 7302584 14 cells4 = true := by decide +kernel

private theorem checked5 : checks 5991864 7302584 14 cells5 = true := by decide +kernel

theorem checked : checks 5991864 7302584 14 cells = true :=
  checks_append (checks_append (checks_append (checks_append (checks_append (checked0) checked1) checked2) checked3) checked4) checked5

end Stage7C.Sign80.Lobatto.Band076
