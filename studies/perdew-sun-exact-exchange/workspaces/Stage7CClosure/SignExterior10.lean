import Stage7CClosure.SignTailGrid
import Stage7CClosure.SignedBatch121
import Stage7CClosure.SignedBatch122
import Stage7CClosure.SignedBatch123
import Stage7CClosure.SignedBatch124
import Stage7CClosure.SignedBatch125

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def region121 : Region := ⟨Signed.signed121, 4980736, [5157028593664], none⟩
theorem outer121 : region121.check = true := by decide +kernel

def region122 : Region := ⟨Signed.signed122, 4194304, [5500625977344], none⟩
theorem outer122 : region122.check = true := by decide +kernel

def region123 : Region := ⟨Signed.signed123, 4194304, [5844223361024], none⟩
theorem outer123 : region123.check = true := by decide +kernel

def region124 : Region := ⟨Signed.signed124, 4194304, [6325259698176], none⟩
theorem outer124 : region124.check = true := by decide +kernel

def region125 : Region := ⟨Signed.signed125, 3801088, [6668857081856], none⟩
theorem outer125 : region125.check = true := by decide +kernel


end Stage7C.Sign
