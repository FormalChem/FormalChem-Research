import Stage7CClosure.SignedGrid
import Stage7CClosure.RefinedBatch130

namespace Stage7C.Signed
open Dyad
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

def signed132 : RowPlan :=
  (refined130[2]'(by decide +kernel),
   ⟨[], 0x0, []⟩)

private theorem step0 : (checks signed132).all id = true := by decide +kernel

theorem signed132_ok : verified signed132 = true := by
  rw [verified,Bool.and_eq_true]
  exact ⟨rfl, step0⟩

end Stage7C.Signed
