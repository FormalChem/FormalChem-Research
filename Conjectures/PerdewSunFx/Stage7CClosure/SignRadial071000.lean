import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis004
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.SignColumns071000
import Stage7CClosure.SignWindows071000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job071_0000 : Job table071 :=
  ⟨Adaptive.basis0000, some columns071_000, values071% Adaptive.basis0000, 0, (0,0,1), 91475821491586967040940882914063, 126, [(slice071_000_0, false)]⟩
theorem ok071_0000 : run table071 367911501354839247425789667999481856 450988251091396489482277609267003392 0 job071_0000 = true := by decide +kernel

def job071_0001 : Job table071 :=
  ⟨Adaptive.basis0001, some columns071_000, values071% Adaptive.basis0001, 0, (0,0,1), 91437616057997177713910759904800, 126, [(slice071_000_0, false)]⟩
theorem ok071_0001 : run table071 367911501354839247425789667999481856 450988251091396489482277609267003392 0 job071_0001 = true := by decide +kernel

def job071_0002 : Job table071 :=
  ⟨Adaptive.basis0223, some columns071_000, values071% Adaptive.basis0223, 0, (0,0,1), 91288934232694442418892388564390, 126, [(slice071_000_0, false)]⟩
theorem ok071_0002 : run table071 367911501354839247425789667999481856 450988251091396489482277609267003392 0 job071_0002 = true := by decide +kernel

def job071_0003 : Job table071 :=
  ⟨Adaptive.basis0027, some columns071_000, values071% Adaptive.basis0027, 0, (0,0,1), 91214736664268149705269628341708, 129, [(slice071_000_0, false)]⟩
theorem ok071_0003 : run table071 367911501354839247425789667999481856 450988251091396489482277609267003392 0 job071_0003 = true := by decide +kernel

def job071_0004 : Job table071 :=
  ⟨Adaptive.basis0002, some columns071_000, values071% Adaptive.basis0002, 0, (0,0,1), 14452960118190430851988466513594217, 145, [(slice071_000_0, false)]⟩
theorem ok071_0004 : run table071 367911501354839247425789667999481856 450988251091396489482277609267003392 0 job071_0004 = true := by decide +kernel

def job071_0005 : Job table071 :=
  ⟨Adaptive.basis0003, some columns071_000, values071% Adaptive.basis0003, 0, (0,0,1), 22672886662841463969737966539411082, 152, [(slice071_000_0, false)]⟩
theorem ok071_0005 : run table071 367911501354839247425789667999481856 450988251091396489482277609267003392 0 job071_0005 = true := by decide +kernel


end Stage7C.Sign
