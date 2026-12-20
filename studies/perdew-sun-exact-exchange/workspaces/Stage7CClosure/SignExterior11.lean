import Stage7CClosure.SignTailGrid
import Stage7CClosure.SignedBatch126
import Stage7CClosure.SignedBatch127
import Stage7CClosure.SignedBatch128
import Stage7CClosure.SignedBatch129
import Stage7CClosure.SignedBatch130

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def region126 : Region := ⟨Signed.signed126, 3801088, [6840655773696], none⟩
theorem outer126 : region126.check = true := by decide +kernel

def region127 : Region := ⟨Signed.signed127, 3801088, [7012454465536], none⟩
theorem outer127 : region127.check = true := by decide +kernel

def region128 : Region := ⟨Signed.signed128, 3801088, [7424771325952], none⟩
theorem outer128 : region128.check = true := by decide +kernel

def region129 : Region := ⟨Signed.signed129, 3407872, [7450541129728, 7476310933504, 7527850541056, 7630929756160, 7837088186368], none⟩
theorem outer129 : region129.check = true := by decide +kernel

def region130 : Region := ⟨Signed.signed130, 3407872, [8249405046784], none⟩
theorem outer130 : region130.check = true := by decide +kernel


end Stage7C.Sign
