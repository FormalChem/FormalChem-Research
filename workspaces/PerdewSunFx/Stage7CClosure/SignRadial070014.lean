import Stage7CClosure.AdaptiveBasis038
import Stage7CClosure.SignBasis025
import Stage7CClosure.SignBasis037
import Stage7CClosure.SignColumns070002
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070005
import Stage7CClosure.SignWindows070006
import Stage7CClosure.SignWindows070010

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0084 : Job table070 :=
  ⟨Adaptive.basis0230, some columns070_009, values070% Adaptive.basis0230, 0, (0,0,1), 87113426320625230210023103, 1924, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0084 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0084 = true := by decide +kernel

def job070_0085 : Job table070 :=
  ⟨Adaptive.basis0231, some columns070_009, values070% Adaptive.basis0231, 0, (0,0,1), 97477225379662212619649436, 1925, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0085 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0085 = true := by decide +kernel

def job070_0086 : Job table070 :=
  ⟨radial0223, some columns070_010, values070% radial0223, 0, (0,0,1), 13764616919078687487722135, 1925, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0086 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0086 = true := by decide +kernel

def job070_0087 : Job table070 :=
  ⟨radial0154, some columns070_010, values070% radial0154, 0, (0,0,1), 7797023003512791819894375, 1926, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0087 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0087 = true := by decide +kernel

def job070_0088 : Job table070 :=
  ⟨radial0224, some columns070_010, values070% radial0224, 0, (0,0,1), 149273573325927401116736239, 1927, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0088 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0088 = true := by decide +kernel

def job070_0089 : Job table070 :=
  ⟨radial0225, some columns070_010, values070% radial0225, 0, (0,0,1), 142449203070760921558578891, 1928, [(slice070_001_0, false), (slice070_006_0, false)]⟩
theorem ok070_0089 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0089 = true := by decide +kernel


end Stage7C.Sign
