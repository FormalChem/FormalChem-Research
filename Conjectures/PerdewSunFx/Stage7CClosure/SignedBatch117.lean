import Stage7CClosure.SignedGrid
import Stage7CClosure.RefinedBatch110

namespace Stage7C.Signed
open Dyad
set_option maxRecDepth 32768
set_option maxHeartbeats 120000000

def signed117 : RowPlan :=
  (refined110[7]'(by decide +kernel),
   ⟨[], 0x0, []⟩)

private theorem step0 : (checks signed117).all id = true := by decide +kernel

theorem signed117_ok : verified signed117 = true := by
  rw [verified,Bool.and_eq_true]
  exact ⟨rfl, step0⟩

end Stage7C.Signed
