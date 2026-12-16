import Stage7CClosure.SignTailGrid
import Stage7CClosure.SignedBatch081
import Stage7CClosure.SignedBatch082
import Stage7CClosure.SignedBatch083
import Stage7CClosure.SignedBatch084
import Stage7CClosure.SignedBatch085

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def region081 : Region := ⟨Signed.signed081, 47169488, [68029218816, 70713573376, 76082282496], none⟩
theorem outer081 : region081.check = true := by decide +kernel

def region082 : Region := ⟨Signed.signed082, 47169488, [80377249792, 84672217088, 88967184384, 93262151680], none⟩
theorem outer082 : region082.check = true := by decide +kernel

def region083 : Region := ⟨Signed.signed083, 47169488, [98630860800, 103999569920, 114736988160], none⟩
theorem outer083 : region083.check = true := by decide +kernel

def region084 : Region := ⟨Signed.signed084, 47169488, [125474406400, 136211824640], none⟩
theorem outer084 : region084.check = true := by decide +kernel

def region085 : Region := ⟨Signed.signed085, 47169488, [157686661120], none⟩
theorem outer085 : region085.check = true := by decide +kernel


end Stage7C.Sign
