import Stage7CClosure.SignedGrid
import Stage7CClosure.RefinedBatch090

namespace Stage7C.Signed
open Dyad
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

def signed096 : RowPlan :=
  (refined090[6]'(by decide +kernel),
   ⟨[], 0x0, []⟩)

private theorem step0 : (checks signed096).all id = true := by decide +kernel

theorem signed096_ok : verified signed096 = true := by
  rw [verified,Bool.and_eq_true]
  exact ⟨rfl, step0⟩

end Stage7C.Signed
