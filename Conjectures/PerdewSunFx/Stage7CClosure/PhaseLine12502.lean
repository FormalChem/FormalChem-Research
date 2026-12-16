import Stage7CClosure.PhaseCases125

namespace Stage7C.Phase.Vector.Band125
set_option maxHeartbeats 120000000
set_option maxRecDepth 32768

theorem lines02 : lines 1544252856 1628138936 cell02 = true := by decide +kernel
theorem controls02 : onNet cell02.panel = true := by decide +kernel

end Stage7C.Phase.Vector.Band125
