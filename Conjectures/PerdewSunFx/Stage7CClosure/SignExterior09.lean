import Stage7CClosure.SignTailGrid
import Stage7CClosure.SignedBatch116
import Stage7CClosure.SignedBatch117
import Stage7CClosure.SignedBatch118
import Stage7CClosure.SignedBatch119
import Stage7CClosure.SignedBatch120

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def region116 : Region := ⟨Signed.signed116, 5499168, [3988797489152], none⟩
theorem outer116 : region116.check = true := by decide +kernel

def region117 : Region := ⟨Signed.signed117, 5499168, [4194955919360], none⟩
theorem outer117 : region117.check = true := by decide +kernel

def region118 : Region := ⟨Signed.signed118, 4980736, [4435474087936], none⟩
theorem outer118 : region118.check = true := by decide +kernel

def region119 : Region := ⟨Signed.signed119, 4980736, [4675992256512], none⟩
theorem outer119 : region119.check = true := by decide +kernel

def region120 : Region := ⟨Signed.signed120, 4980736, [4916510425088], none⟩
theorem outer120 : region120.check = true := by decide +kernel


end Stage7C.Sign
