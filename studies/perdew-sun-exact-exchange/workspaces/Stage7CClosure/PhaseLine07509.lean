import Stage7CClosure.PhaseCases075

namespace Stage7C.Phase.Vector.Band075
set_option maxHeartbeats 120000000
set_option maxRecDepth 32768

theorem lines09 : lines 4812216 5991864 cell09 = true := by decide +kernel
theorem controls09 : onNet cell09.panel = true := by decide +kernel

end Stage7C.Phase.Vector.Band075
