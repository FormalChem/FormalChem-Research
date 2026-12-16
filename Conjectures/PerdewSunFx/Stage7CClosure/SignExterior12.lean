import Stage7CClosure.SignTailGrid
import Stage7CClosure.SignedBatch131
import Stage7CClosure.SignedBatch132

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def region131 : Region := ⟨Signed.signed131, 3407872, [8661721907200], none⟩
theorem outer131 : region131.check = true := by decide +kernel

def region132 : Region := ⟨Signed.signed132, 3407872, [8796093022208], none⟩
theorem outer132 : region132.check = true := by decide +kernel


end Stage7C.Sign
