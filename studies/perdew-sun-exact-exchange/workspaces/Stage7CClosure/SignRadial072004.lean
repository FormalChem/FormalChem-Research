import Stage7CClosure.SignBasis046
import Stage7CClosure.SignColumns072000
import Stage7CClosure.SignWindows072000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job072_0024 : Job table072 :=
  ⟨radial0277, some columns072_001, values072% radial0277, 0, (0,0,1), 3695406704077280133946431971832, 1365, [(slice072_000_0, true)]⟩
theorem ok072_0024 : run table072 450988251091396489482277609267003392 554834188262093042052887535851405312 0 job072_0024 = true := by decide +kernel


end Stage7C.Sign
