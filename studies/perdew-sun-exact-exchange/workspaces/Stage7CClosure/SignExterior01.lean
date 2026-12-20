import Stage7CClosure.SignBatch076
import Stage7CClosure.SignBatch077
import Stage7CClosure.SignBatch078
import Stage7CClosure.SignBatch079
import Stage7CClosure.SignBatch080
import Stage7CClosure.SignTailGrid
import Stage7CClosure.SignedBatch076
import Stage7CClosure.SignedBatch077
import Stage7CClosure.SignedBatch078
import Stage7CClosure.SignedBatch079
import Stage7CClosure.SignedBatch080

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def region076 : Region := ⟨Signed.signed076, 55924032, [27227029504, 29911384064], some batch076⟩
theorem outer076 : region076.check = true := by decide +kernel

def region077 : Region := ⟨Signed.signed077, 45438272, [30582472704, 31253561344, 31924649984, 32595738624, 33266827264, 33937915904, 35280093184], some batch077⟩
theorem outer077 : region077.check = true := by decide +kernel

def region078 : Region := ⟨Signed.signed078, 45438272, [36353835008, 37427576832, 38501318656, 39575060480, 41722544128, 43870027776], some batch078⟩
theorem outer078 : region078.check = true := by decide +kernel

def region079 : Region := ⟨Signed.signed079, 45438272, [46554382336, 49238736896, 51923091456, 54607446016], some batch079⟩
theorem outer079 : region079.check = true := by decide +kernel

def region080 : Region := ⟨Signed.signed080, 45438272, [57291800576, 59976155136, 62660509696, 65344864256], some batch080⟩
theorem outer080 : region080.check = true := by decide +kernel


end Stage7C.Sign
