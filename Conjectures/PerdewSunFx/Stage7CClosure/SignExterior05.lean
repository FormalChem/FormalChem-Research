import Stage7CClosure.SignTailGrid
import Stage7CClosure.SignedBatch096
import Stage7CClosure.SignedBatch097
import Stage7CClosure.SignedBatch098
import Stage7CClosure.SignedBatch099
import Stage7CClosure.SignedBatch100

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def region096 : Region := ⟨Signed.signed096, 18344224, [746097180672, 793341820928], none⟩
theorem outer096 : region096.check = true := by decide +kernel

def region097 : Region := ⟨Signed.signed097, 16509216, [819111624704, 844881428480, 896421036032], none⟩
theorem outer097 : region097.check = true := by decide +kernel

def region098 : Region := ⟨Signed.signed098, 16509216, [1016680120320], none⟩
theorem outer098 : region098.check = true := by decide +kernel

def region099 : Region := ⟨Signed.signed099, 14674208, [1136939204608], none⟩
theorem outer099 : region099.check = true := by decide +kernel

def region100 : Region := ⟨Signed.signed100, 12839200, [1205658681344, 1274378158080], none⟩
theorem outer100 : region100.check = true := by decide +kernel


end Stage7C.Sign
