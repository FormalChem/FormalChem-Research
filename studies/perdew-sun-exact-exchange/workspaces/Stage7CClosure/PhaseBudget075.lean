import Stage7CClosure.PhaseStrip

namespace Stage7C.Phase.Mass
set_option maxHeartbeats 80000000
set_option maxRecDepth 32768

theorem strip075 : strip (strips[75]'(by decide +kernel)) = true := by decide +kernel

end Stage7C.Phase.Mass
