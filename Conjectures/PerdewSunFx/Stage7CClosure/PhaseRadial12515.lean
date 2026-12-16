import Stage7CClosure.PhaseRow12515
import Stage7CClosure.PhasePrice125

namespace Stage7C.Phase.Vector.Band125.Row15
set_option maxHeartbeats 120000000
set_option maxRecDepth 32768

def testNode := pointCheck frozen sample125.panel 15
theorem admissible_ok : admissible frozen.t = true := by decide +kernel
private theorem p0 : each (fun j => testNode (0+j)) 4 = true := by decide +kernel
private theorem p4 : each (fun j => testNode (4+j)) 4 = true := by decide +kernel
private theorem p8 : each (fun j => testNode (8+j)) 4 = true := by decide +kernel
private theorem p12 : each (fun j => testNode (12+j)) 4 = true := by decide +kernel

theorem radial_ok : each testNode 16 = true :=
  extend 12 (extend 8 (extend 4 (extend 0 rfl p0) p4) p8) p12

end Stage7C.Phase.Vector.Band125.Row15
