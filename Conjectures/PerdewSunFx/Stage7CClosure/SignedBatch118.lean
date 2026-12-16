import Stage7CClosure.SignedGrid
import Stage7CClosure.RefinedBatch110

namespace Stage7C.Signed
open Dyad
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

def signed118 : RowPlan :=
  (refined110[8]'(by decide +kernel),
   ⟨[], 0x0, []⟩)

private theorem step0 : (checks signed118).all id = true := by decide +kernel

theorem signed118_ok : verified signed118 = true := by
  rw [verified,Bool.and_eq_true]
  exact ⟨rfl, step0⟩

end Stage7C.Signed
