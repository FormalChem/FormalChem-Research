import Stage7CClosure.SignBasis043
import Stage7CClosure.SignBasis044
import Stage7CClosure.SignColumns071000
import Stage7CClosure.SignWindows071000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job071_0024 : Job table071 :=
  ⟨radial0263, some columns071_001, values071% radial0263, 0, (0,0,1), 1091713907032074593096994700771, 1551, [(slice071_000_0, true)]⟩
theorem ok071_0024 : run table071 367911501354839247425789667999481856 450988251091396489482277609267003392 0 job071_0024 = true := by decide +kernel

def job071_0025 : Job table071 :=
  ⟨radial0264, some columns071_001, values071% radial0264, 0, (0,0,1), 615334889878889884132808777700, 1578, [(slice071_000_0, true)]⟩
theorem ok071_0025 : run table071 367911501354839247425789667999481856 450988251091396489482277609267003392 0 job071_0025 = true := by decide +kernel

def job071_0026 : Job table071 :=
  ⟨radial0265, some columns071_001, values071% radial0265, 0, (0,0,1), 768220748669715510667762204839, 1612, [(slice071_000_0, true)]⟩
theorem ok071_0026 : run table071 367911501354839247425789667999481856 450988251091396489482277609267003392 0 job071_0026 = true := by decide +kernel


end Stage7C.Sign
