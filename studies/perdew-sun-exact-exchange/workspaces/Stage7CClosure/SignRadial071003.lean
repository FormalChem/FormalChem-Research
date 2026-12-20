import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.AdaptiveBasis006
import Stage7CClosure.SignBasis043
import Stage7CClosure.SignColumns071000
import Stage7CClosure.SignWindows071000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job071_0018 : Job table071 :=
  ⟨Adaptive.basis0036, some columns071_000, values071% Adaptive.basis0036, 0, (0,0,1), 11687161240553232100016882422862, 1292, [(slice071_000_0, true)]⟩
theorem ok071_0018 : run table071 367911501354839247425789667999481856 450988251091396489482277609267003392 0 job071_0018 = true := by decide +kernel

def job071_0019 : Job table071 :=
  ⟨radial0259, some columns071_000, values071% radial0259, 0, (0,0,1), 10226833774382931107287189276766, 1319, [(slice071_000_0, true)]⟩
theorem ok071_0019 : run table071 367911501354839247425789667999481856 450988251091396489482277609267003392 0 job071_0019 = true := by decide +kernel

def job071_0020 : Job table071 :=
  ⟨radial0260, some columns071_001, values071% radial0260, 0, (0,0,1), 3695406704077280133946431971832, 1351, [(slice071_000_0, true)]⟩
theorem ok071_0020 : run table071 367911501354839247425789667999481856 450988251091396489482277609267003392 0 job071_0020 = true := by decide +kernel

def job071_0021 : Job table071 :=
  ⟨radial0261, some columns071_001, values071% radial0261, 0, (0,0,1), 475466262909108694806759029474, 1377, [(slice071_000_0, true)]⟩
theorem ok071_0021 : run table071 367911501354839247425789667999481856 450988251091396489482277609267003392 0 job071_0021 = true := by decide +kernel

def job071_0022 : Job table071 :=
  ⟨Adaptive.basis0010, some columns071_001, values071% Adaptive.basis0010, 0, (0,0,1), 1160184622872505697921566822492, 1493, [(slice071_000_0, true)]⟩
theorem ok071_0022 : run table071 367911501354839247425789667999481856 450988251091396489482277609267003392 0 job071_0022 = true := by decide +kernel

def job071_0023 : Job table071 :=
  ⟨radial0262, some columns071_001, values071% radial0262, 0, (0,0,1), 1403086062098078789760879880689, 1520, [(slice071_000_0, true)]⟩
theorem ok071_0023 : run table071 367911501354839247425789667999481856 450988251091396489482277609267003392 0 job071_0023 = true := by decide +kernel


end Stage7C.Sign
