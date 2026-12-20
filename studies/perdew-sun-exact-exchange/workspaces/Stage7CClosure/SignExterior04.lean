import Stage7CClosure.SignTailGrid
import Stage7CClosure.SignedBatch091
import Stage7CClosure.SignedBatch092
import Stage7CClosure.SignedBatch093
import Stage7CClosure.SignedBatch094
import Stage7CClosure.SignedBatch095

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def region091 : Region := ⟨Signed.signed091, 28295120, [381024960512, 406794764288], none⟩
theorem outer091 : region091.check = true := by decide +kernel

def region092 : Region := ⟨Signed.signed092, 28295120, [466924306432], none⟩
theorem outer092 : region092.check = true := by decide +kernel

def region093 : Region := ⟨Signed.signed093, 23576528, [501284044800, 535643783168], none⟩
theorem outer093 : region093.check = true := by decide +kernel

def region094 : Region := ⟨Signed.signed094, 22014240, [574298488832, 612953194496], none⟩
theorem outer094 : region094.check = true := by decide +kernel

def region095 : Region := ⟨Signed.signed095, 22014240, [698852540416], none⟩
theorem outer095 : region095.check = true := by decide +kernel


end Stage7C.Sign
