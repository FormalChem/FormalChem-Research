import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis004
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.SignColumns070000
import Stage7CClosure.SignWindows070002

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job070_0000 : Job table070 :=
  ⟨Adaptive.basis0000, some columns070_000, values070% Adaptive.basis0000, 0, (0,0,1), 91475821491586967040940882914063, 126, [(slice070_002_1, false)]⟩
theorem ok070_0000 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0000 = true := by decide +kernel

def job070_0001 : Job table070 :=
  ⟨Adaptive.basis0001, some columns070_000, values070% Adaptive.basis0001, 0, (0,0,1), 91437616057997177713910759904800, 126, [(slice070_002_1, false)]⟩
theorem ok070_0001 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0001 = true := by decide +kernel

def job070_0002 : Job table070 :=
  ⟨Adaptive.basis0223, some columns070_000, values070% Adaptive.basis0223, 0, (0,0,1), 91288934232694442418892388564390, 126, [(slice070_002_1, false)]⟩
theorem ok070_0002 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0002 = true := by decide +kernel

def job070_0003 : Job table070 :=
  ⟨Adaptive.basis0027, some columns070_000, values070% Adaptive.basis0027, 0, (0,0,1), 91214736664268149705269628341708, 129, [(slice070_002_1, false)]⟩
theorem ok070_0003 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0003 = true := by decide +kernel

def job070_0004 : Job table070 :=
  ⟨Adaptive.basis0002, some columns070_000, values070% Adaptive.basis0002, 0, (0,0,1), 14452960118190430851988466513594217, 145, [(slice070_002_1, false)]⟩
theorem ok070_0004 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0004 = true := by decide +kernel

def job070_0005 : Job table070 :=
  ⟨Adaptive.basis0003, some columns070_000, values070% Adaptive.basis0003, 0, (0,0,1), 22672886662841463969737966539411082, 152, [(slice070_002_1, false)]⟩
theorem ok070_0005 : run table070 315988532769490971140484704707280896 367911501354839247425789667999481856 0 job070_0005 = true := by decide +kernel


end Stage7C.Sign
