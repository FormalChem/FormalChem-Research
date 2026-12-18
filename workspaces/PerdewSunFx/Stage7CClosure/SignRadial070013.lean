import Stage7CClosure.AdaptiveBasis038
import Stage7CClosure.SignBasis011
import Stage7CClosure.SignBasis036
import Stage7CClosure.SignBasis037
import Stage7CClosure.SignColumns070002
import Stage7CClosure.SignWindows070000
import Stage7CClosure.SignWindows070003
import Stage7CClosure.SignWindows070004
import Stage7CClosure.SignWindows070005
import Stage7CClosure.SignWindows070007
import Stage7CClosure.SignWindows070009
import Stage7CClosure.SignWindows070012
import Stage7CClosure.SignWindows070013
import Stage7CClosure.SignWindows070014
import Stage7CClosure.SignWindows070015
import Stage7CClosure.SignWindows070017

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0078 : Job table070 :=
  ⟨radial0221, some columns070_008, values070% radial0221, 0, (0,0,1), 139031919766946276021572985, 1922, [(slice070_000_0, false), (slice070_003_0, false), (slice070_004_0, false), (slice070_007_0, false), (slice070_009_0, false), (slice070_012_0, false), (slice070_014_0, false), (slice070_017_0, false)]⟩
theorem ok070_0078 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0078 = true := by decide +kernel

def job070_0079 : Job table070 :=
  ⟨radial0222, some columns070_008, values070% radial0222, 0, (0,0,1), 141965692418132209321140533, 1922, [(slice070_000_0, false), (slice070_003_0, false), (slice070_005_0, false), (slice070_009_0, false), (slice070_012_0, false), (slice070_015_0, false)]⟩
theorem ok070_0079 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0079 = true := by decide +kernel

def job070_0080 : Job table070 :=
  ⟨radial0069, some columns070_008, values070% radial0069, 0, (0,0,1), 70291482844423847428626716, 1922, [(slice070_000_0, false), (slice070_003_0, false), (slice070_004_0, false), (slice070_007_0, false), (slice070_009_0, false), (slice070_012_0, false), (slice070_015_0, false)]⟩
theorem ok070_0080 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0080 = true := by decide +kernel

def job070_0081 : Job table070 :=
  ⟨radial0070, some columns070_008, values070% radial0070, 0, (0,0,1), 78372696536743468890826889, 1923, [(slice070_000_0, false), (slice070_003_0, false), (slice070_005_0, false), (slice070_009_0, false), (slice070_013_0, false)]⟩
theorem ok070_0081 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0081 = true := by decide +kernel

def job070_0082 : Job table070 :=
  ⟨Adaptive.basis0228, some columns070_009, values070% Adaptive.basis0228, 0, (0,0,1), 58795851496810776455960221, 1923, [(slice070_000_0, false), (slice070_003_0, false), (slice070_005_0, false), (slice070_009_0, false), (slice070_013_0, false)]⟩
theorem ok070_0082 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0082 = true := by decide +kernel

def job070_0083 : Job table070 :=
  ⟨Adaptive.basis0229, some columns070_009, values070% Adaptive.basis0229, 0, (0,0,1), 74323004663587280090883829, 1924, [(slice070_000_0, false), (slice070_003_0, false), (slice070_005_0, false), (slice070_009_0, false), (slice070_013_0, false)]⟩
theorem ok070_0083 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0083 = true := by decide +kernel


end Stage7C.Sign
