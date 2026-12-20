import Stage7CClosure.PhaseCases125

namespace Stage7C.Phase.Vector.Band125
set_option maxHeartbeats 120000000
set_option maxRecDepth 32768

theorem lines09 : lines 1544252856 1628138936 cell09 = true := by decide +kernel
theorem controls09 : onNet cell09.panel = true := by decide +kernel

end Stage7C.Phase.Vector.Band125
