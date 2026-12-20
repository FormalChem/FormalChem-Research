import Stage7CClosure.Sign80Data118

namespace Stage7C.Sign80.Lobatto.Band118
open Phase
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

private theorem checked0 : checks 1024159160 1082879416 14 cells0 = true := by decide +kernel

private theorem checked1 : checks 1024159160 1082879416 14 cells1 = true := by decide +kernel

private theorem checked2 : checks 1024159160 1082879416 14 cells2 = true := by decide +kernel

private theorem checked3 : checks 1024159160 1082879416 14 cells3 = true := by decide +kernel

private theorem checked4 : checks 1024159160 1082879416 14 cells4 = true := by decide +kernel

private theorem checked5 : checks 1024159160 1082879416 14 cells5 = true := by decide +kernel

private theorem checked6 : checks 1024159160 1082879416 14 cells6 = true := by decide +kernel

private theorem checked7 : checks 1024159160 1082879416 14 cells7 = true := by decide +kernel

private theorem checked8 : checks 1024159160 1082879416 14 cells8 = true := by decide +kernel

private theorem checked9 : checks 1024159160 1082879416 14 cells9 = true := by decide +kernel

private theorem checked10 : checks 1024159160 1082879416 14 cells10 = true := by decide +kernel

theorem checked : checks 1024159160 1082879416 14 cells = true :=
  checks_append (checks_append (checks_append (checks_append (checks_append (checks_append (checks_append (checks_append (checks_append (checks_append (checked0) checked1) checked2) checked3) checked4) checked5) checked6) checked7) checked8) checked9) checked10

end Stage7C.Sign80.Lobatto.Band118
