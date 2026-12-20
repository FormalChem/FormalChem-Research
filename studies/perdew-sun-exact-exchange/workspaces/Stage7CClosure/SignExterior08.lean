import Stage7CClosure.SignTailGrid
import Stage7CClosure.SignedBatch111
import Stage7CClosure.SignedBatch112
import Stage7CClosure.SignedBatch113
import Stage7CClosure.SignedBatch114
import Stage7CClosure.SignedBatch115

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def region111 : Region := ⟨Signed.signed111, 6416672, [2790501613568, 2829156319232, 2906465730560, 3061084553216], none⟩
theorem outer111 : region111.check = true := by decide +kernel

def region112 : Region := ⟨Signed.signed112, 6416672, [3404681936896], none⟩
theorem outer112 : region112.check = true := by decide +kernel

def region113 : Region := ⟨Signed.signed113, 5499168, [3593660497920], none⟩
theorem outer113 : region113.check = true := by decide +kernel

def region114 : Region := ⟨Signed.signed114, 5499168, [3688149778432], none⟩
theorem outer114 : region114.check = true := by decide +kernel

def region115 : Region := ⟨Signed.signed115, 5499168, [3782639058944], none⟩
theorem outer115 : region115.check = true := by decide +kernel


end Stage7C.Sign
