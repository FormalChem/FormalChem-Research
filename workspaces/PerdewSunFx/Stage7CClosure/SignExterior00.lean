import Stage7CClosure.SignBatch071
import Stage7CClosure.SignBatch072
import Stage7CClosure.SignBatch073
import Stage7CClosure.SignBatch074
import Stage7CClosure.SignBatch075
import Stage7CClosure.SignTailGrid
import Stage7CClosure.SignedBatch071
import Stage7CClosure.SignedBatch072
import Stage7CClosure.SignedBatch073
import Stage7CClosure.SignedBatch074
import Stage7CClosure.SignedBatch075

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def region071 : Region := ⟨Signed.signed071, 55924032, [9644507136, 9778724864, 10047160320, 10315595776, 10584031232, 10852466688, 11120902144, 11389337600, 11657773056], some batch071⟩
theorem outer071 : region071.check = true := by decide +kernel

def region072 : Region := ⟨Signed.signed072, 55924032, [11993317376, 12328861696, 12999950336, 13671038976, 14342127616], some batch072⟩
theorem outer072 : region072.check = true := by decide +kernel

def region073 : Region := ⟨Signed.signed073, 55924032, [15013216256, 15684304896, 17026482176], some batch073⟩
theorem outer073 : region073.check = true := by decide +kernel

def region074 : Region := ⟨Signed.signed074, 55924032, [18368659456, 19710836736], some batch074⟩
theorem outer074 : region074.check = true := by decide +kernel

def region075 : Region := ⟨Signed.signed075, 55924032, [22126755840, 24542674944], some batch075⟩
theorem outer075 : region075.check = true := by decide +kernel


end Stage7C.Sign
