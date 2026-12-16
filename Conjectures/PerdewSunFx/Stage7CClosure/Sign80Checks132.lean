import Stage7CClosure.Sign80Data132

namespace Stage7C.Sign80.Lobatto.Band132
open Phase
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

private theorem checked0 : checks 2114678200 2147483648 10 cells0 = true := by decide +kernel

private theorem checked1 : checks 2114678200 2147483648 10 cells1 = true := by decide +kernel

private theorem checked2 : checks 2114678200 2147483648 10 cells2 = true := by decide +kernel

private theorem checked3 : checks 2114678200 2147483648 10 cells3 = true := by decide +kernel

private theorem checked4 : checks 2114678200 2147483648 10 cells4 = true := by decide +kernel

private theorem checked5 : checks 2114678200 2147483648 10 cells5 = true := by decide +kernel

private theorem checked6 : checks 2114678200 2147483648 10 cells6 = true := by decide +kernel

private theorem checked7 : checks 2114678200 2147483648 10 cells7 = true := by decide +kernel

private theorem checked8 : checks 2114678200 2147483648 10 cells8 = true := by decide +kernel

private theorem checked9 : checks 2114678200 2147483648 10 cells9 = true := by decide +kernel

private theorem checked10 : checks 2114678200 2147483648 10 cells10 = true := by decide +kernel

private theorem checked11 : checks 2114678200 2147483648 10 cells11 = true := by decide +kernel

private theorem checked12 : checks 2114678200 2147483648 10 cells12 = true := by decide +kernel

private theorem checked13 : checks 2114678200 2147483648 10 cells13 = true := by decide +kernel

private theorem checked14 : checks 2114678200 2147483648 10 cells14 = true := by decide +kernel

private theorem checked15 : checks 2114678200 2147483648 10 cells15 = true := by decide +kernel

theorem checked : checks 2114678200 2147483648 10 cells = true :=
  checks_append (checks_append (checks_append (checks_append (checks_append (checks_append (checks_append (checks_append (checks_append (checks_append (checks_append (checks_append (checks_append (checks_append (checks_append (checked0) checked1) checked2) checked3) checked4) checked5) checked6) checked7) checked8) checked9) checked10) checked11) checked12) checked13) checked14) checked15

end Stage7C.Sign80.Lobatto.Band132
