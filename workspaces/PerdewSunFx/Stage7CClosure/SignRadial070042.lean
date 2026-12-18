import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.SignColumns070000
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0252 : Job table070 :=
  ⟨Adaptive.basis0346, some columns070_000, values070% Adaptive.basis0346, 0, (0,0,1), 4722366482869645213695, 1992, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0252 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0252 = true := by decide +kernel

def job070_0253 : Job table070 :=
  ⟨Adaptive.basis0134, some columns070_000, values070% Adaptive.basis0134, 0, (0,0,1), 4722366482869645213695, 1992, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0253 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0253 = true := by decide +kernel

def job070_0254 : Job table070 :=
  ⟨Adaptive.basis0135, some columns070_000, values070% Adaptive.basis0135, 0, (0,0,1), 4722366482869645213695, 1992, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0254 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0254 = true := by decide +kernel

def job070_0255 : Job table070 :=
  ⟨Adaptive.basis0492, some columns070_000, values070% Adaptive.basis0492, 0, (0,0,1), 4722366482869645213695, 1993, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0255 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0255 = true := by decide +kernel

def job070_0256 : Job table070 :=
  ⟨Adaptive.basis0136, some columns070_000, values070% Adaptive.basis0136, 0, (0,0,1), 4722366482869645213695, 1993, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0256 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0256 = true := by decide +kernel

def job070_0257 : Job table070 :=
  ⟨Adaptive.basis0137, some columns070_000, values070% Adaptive.basis0137, 0, (0,0,1), 4722366482869645213695, 1993, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0257 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0257 = true := by decide +kernel


end Stage7C.Sign
