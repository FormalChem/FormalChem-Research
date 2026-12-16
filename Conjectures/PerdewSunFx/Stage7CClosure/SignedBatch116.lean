import Stage7CClosure.SignedGrid
import Stage7CClosure.RefinedBatch110

namespace Stage7C.Signed
open Dyad
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

def signed116 : RowPlan :=
  (refined110[6]'(by decide +kernel),
   ⟨[], 0x0, []⟩)

private theorem step0 : (checks signed116).all id = true := by decide +kernel

theorem signed116_ok : verified signed116 = true := by
  rw [verified,Bool.and_eq_true]
  exact ⟨rfl, step0⟩

end Stage7C.Signed
