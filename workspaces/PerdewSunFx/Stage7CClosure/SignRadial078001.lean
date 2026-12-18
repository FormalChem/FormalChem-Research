import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.SignColumns078000
import Stage7CClosure.SignWindows078000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job078_0006 : Job table078 :=
  ⟨Adaptive.basis0008, some columns078_000, values078% Adaptive.basis0008, 0, (0,0,1), 7792341172510913922505092877040886, 416, [(slice078_000_0, true)]⟩
theorem ok078_0006 : run table078 1364832498193526152103644963209740288 1697139497139755120329596728279826432 0 job078_0006 = true := by decide +kernel


end Stage7C.Sign
