import Stage7CClosure.SignBasis033
import Stage7CClosure.SignBasis034
import Stage7CClosure.SignColumns070001
import Stage7CClosure.SignColumns070002
import Stage7CClosure.SignWindows070001
import Stage7CClosure.SignWindows070005
import Stage7CClosure.SignWindows070009
import Stage7CClosure.SignWindows070010
import Stage7CClosure.SignWindows070012
import Stage7CClosure.SignWindows070013
import Stage7CClosure.SignWindows070014
import Stage7CClosure.SignWindows070015
import Stage7CClosure.SignWindows070017

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0060 : Job table070 :=
  ⟨radial0203, some columns070_007, values070% radial0203, 0, (0,0,1), 922015821961306967667843151, 1917, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, true)]⟩
theorem ok070_0060 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0060 = true := by decide +kernel

def job070_0061 : Job table070 :=
  ⟨radial0204, some columns070_007, values070% radial0204, 0, (0,0,1), 806556766013745966786824657, 1917, [(slice070_001_0, false), (slice070_005_0, false), (slice070_010_0, false)]⟩
theorem ok070_0061 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0061 = true := by decide +kernel

def job070_0062 : Job table070 :=
  ⟨radial0205, some columns070_008, values070% radial0205, 0, (0,0,1), 659898954875172182027523415, 1918, [(slice070_001_0, false), (slice070_005_0, false), (slice070_009_0, false), (slice070_013_0, false)]⟩
theorem ok070_0062 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0062 = true := by decide +kernel

def job070_0063 : Job table070 :=
  ⟨radial0206, some columns070_008, values070% radial0206, 0, (0,0,1), 556855704991569034190943224, 1918, [(slice070_001_0, false), (slice070_005_0, false), (slice070_009_0, false), (slice070_012_0, false), (slice070_015_0, false)]⟩
theorem ok070_0063 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0063 = true := by decide +kernel

def job070_0064 : Job table070 :=
  ⟨radial0207, some columns070_008, values070% radial0207, 0, (0,0,1), 453266486369967157221524578, 1919, [(slice070_001_0, false), (slice070_005_0, false), (slice070_009_0, false), (slice070_012_0, false), (slice070_014_0, false), (slice070_017_0, false)]⟩
theorem ok070_0064 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0064 = true := by decide +kernel

def job070_0065 : Job table070 :=
  ⟨radial0208, some columns070_008, values070% radial0208, 0, (0,0,1), 505055897778739432803069662, 1919, [(slice070_001_0, false), (slice070_005_0, false), (slice070_009_0, false), (slice070_013_0, false)]⟩
theorem ok070_0065 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0065 = true := by decide +kernel


end Stage7C.Sign
