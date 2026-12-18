import Stage7CClosure.SignTailGrid
import Stage7CClosure.SignedBatch106
import Stage7CClosure.SignedBatch107
import Stage7CClosure.SignedBatch108
import Stage7CClosure.SignedBatch109
import Stage7CClosure.SignedBatch110

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def region106 : Region := ⟨Signed.signed106, 8251680, [2056062205952, 2116191748096, 2236450832384], none⟩
theorem outer106 : region106.check = true := by decide +kernel

def region107 : Region := ⟨Signed.signed107, 8251680, [2356709916672], none⟩
theorem outer107 : region107.check = true := by decide +kernel

def region108 : Region := ⟨Signed.signed108, 7334176, [2476969000960], none⟩
theorem outer108 : region108.check = true := by decide +kernel

def region109 : Region := ⟨Signed.signed109, 7334176, [2614407954432], none⟩
theorem outer109 : region109.check = true := by decide +kernel

def region110 : Region := ⟨Signed.signed110, 7334176, [2751846907904], none⟩
theorem outer110 : region110.check = true := by decide +kernel


end Stage7C.Sign
