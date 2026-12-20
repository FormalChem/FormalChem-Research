import Stage7CClosure.AdaptiveBasis062
import Stage7CClosure.AdaptiveBasis063
import Stage7CClosure.SignBasis037
import Stage7CClosure.SignColumns070002
import Stage7CClosure.SignColumns070003
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070006

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0096 : Job table070 :=
  ⟨radial0226, some columns070_011, values070% radial0226, 0, (0,0,1), 96586365038057044191662332, 1931, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0096 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0096 = true := by decide +kernel

def job070_0097 : Job table070 :=
  ⟨radial0227, some columns070_011, values070% radial0227, 0, (0,0,1), 90609066081321391366828070, 1931, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0097 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0097 = true := by decide +kernel

def job070_0098 : Job table070 :=
  ⟨Adaptive.basis0375, some columns070_011, values070% Adaptive.basis0375, 0, (0,0,1), 5424912246873520977989014, 1932, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0098 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0098 = true := by decide +kernel

def job070_0099 : Job table070 :=
  ⟨Adaptive.basis0376, some columns070_011, values070% Adaptive.basis0376, 0, (0,0,1), 11580370406596363379966671, 1932, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0099 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0099 = true := by decide +kernel

def job070_0100 : Job table070 :=
  ⟨Adaptive.basis0377, some columns070_012, values070% Adaptive.basis0377, 0, (0,0,1), 2668120688292643712340645, 1933, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0100 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0100 = true := by decide +kernel

def job070_0101 : Job table070 :=
  ⟨Adaptive.basis0378, some columns070_012, values070% Adaptive.basis0378, 0, (0,0,1), 14138490227596048943570058, 1933, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0101 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0101 = true := by decide +kernel


end Stage7C.Sign
