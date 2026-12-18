import Stage7CClosure.TailTable

namespace Stage7C.Dyad

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem row3 : rowOK 3 = true := by decide +kernel

end Stage7C.Dyad
