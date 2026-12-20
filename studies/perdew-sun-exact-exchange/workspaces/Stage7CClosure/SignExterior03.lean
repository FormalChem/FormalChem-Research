import Stage7CClosure.SignTailGrid
import Stage7CClosure.SignedBatch086
import Stage7CClosure.SignedBatch087
import Stage7CClosure.SignedBatch088
import Stage7CClosure.SignedBatch089
import Stage7CClosure.SignedBatch090

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def region086 : Region := ⟨Signed.signed086, 37732304, [161444757504, 165202853888, 172719046656, 180235239424, 187751432192], none⟩
theorem outer086 : region086.check = true := by decide +kernel

def region087 : Region := ⟨Signed.signed087, 37732304, [204931301376, 222111170560], none⟩
theorem outer087 : region087.check = true := by decide +kernel

def region088 : Region := ⟨Signed.signed088, 33013712, [232848588800, 243586007040, 265060843520], none⟩
theorem outer088 : region088.check = true := by decide +kernel

def region089 : Region := ⟨Signed.signed089, 33013712, [286535680000, 308010516480], none⟩
theorem outer089 : region089.check = true := by decide +kernel

def region090 : Region := ⟨Signed.signed090, 28295120, [319821676544, 331632836608, 355255156736], none⟩
theorem outer090 : region090.check = true := by decide +kernel


end Stage7C.Sign
