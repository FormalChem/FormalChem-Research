import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.SignColumns079000
import Stage7CClosure.SignWindows079000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job079_0006 : Job table079 :=
  ⟨Adaptive.basis0007, some columns079_000, values079% Adaptive.basis0007, 0, (0,0,1), 20952263483719065550414322351739340, 259, [(slice079_000_0, true)]⟩
theorem ok079_0006 : run table079 1697139497139755120329596728279826432 2112523245822541330612036434617434112 0 job079_0006 = true := by decide +kernel


end Stage7C.Sign
