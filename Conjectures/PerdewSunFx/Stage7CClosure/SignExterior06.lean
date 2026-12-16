import Stage7CClosure.SignTailGrid
import Stage7CClosure.SignedBatch101
import Stage7CClosure.SignedBatch102
import Stage7CClosure.SignedBatch103
import Stage7CClosure.SignedBatch104
import Stage7CClosure.SignedBatch105

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def region101 : Region := ⟨Signed.signed101, 12839200, [1351687569408], none⟩
theorem outer101 : region101.check = true := by decide +kernel

def region102 : Region := ⟨Signed.signed102, 11004192, [1356519407616, 1361351245824, 1371014922240, 1390342275072, 1428996980736], none⟩
theorem outer102 : region102.check = true := by decide +kernel

def region103 : Region := ⟨Signed.signed103, 11004192, [1600795672576], none⟩
theorem outer103 : region103.check = true := by decide +kernel

def region104 : Region := ⟨Signed.signed104, 11004192, [1789774233600], none⟩
theorem outer104 : region104.check = true := by decide +kernel

def region105 : Region := ⟨Signed.signed105, 9169184, [1892853448704, 1995932663808], none⟩
theorem outer105 : region105.check = true := by decide +kernel


end Stage7C.Sign
