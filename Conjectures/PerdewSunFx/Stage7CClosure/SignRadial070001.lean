import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.SignBasis003
import Stage7CClosure.SignColumns070000
import Stage7CClosure.SignWindows070002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0006 : Job table070 :=
  ⟨Adaptive.basis0004, some columns070_000, values070% Adaptive.basis0004, 0, (0,0,1), 27340822322158086579665135249388025, 159, [(slice070_002_1, false)]⟩
theorem ok070_0006 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0006 = true := by decide +kernel

def job070_0007 : Job table070 :=
  ⟨Adaptive.basis0005, some columns070_000, values070% Adaptive.basis0005, 0, (0,0,1), 26629786610116225431326094303094182, 171, [(slice070_002_1, false)]⟩
theorem ok070_0007 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0007 = true := by decide +kernel

def job070_0008 : Job table070 :=
  ⟨Adaptive.basis0006, some columns070_000, values070% Adaptive.basis0006, 0, (0,0,1), 24593175893932697961130379466288337, 237, [(slice070_002_1, false)]⟩
theorem ok070_0008 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0008 = true := by decide +kernel

def job070_0009 : Job table070 :=
  ⟨Adaptive.basis0007, some columns070_000, values070% Adaptive.basis0007, 0, (0,0,1), 20952263483719065550414322351739340, 259, [(slice070_002_1, false)]⟩
theorem ok070_0009 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0009 = true := by decide +kernel

def job070_0010 : Job table070 :=
  ⟨Adaptive.basis0008, some columns070_000, values070% Adaptive.basis0008, 0, (0,0,1), 7792341172510913922505092877040886, 416, [(slice070_002_1, true)]⟩
theorem ok070_0010 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0010 = true := by decide +kernel

def job070_0011 : Job table070 :=
  ⟨radial0020, some columns070_000, values070% radial0020, 0, (0,0,1), 399076854419989291047024097575777, 929, [(slice070_002_1, true)]⟩
theorem ok070_0011 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0011 = true := by decide +kernel


end Stage7C.Sign
