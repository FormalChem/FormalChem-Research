import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis004
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.SignColumns072000
import Stage7CClosure.SignWindows072000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job072_0000 : Job table072 :=
  ⟨Adaptive.basis0000, some columns072_000, values072% Adaptive.basis0000, 0, (0,0,1), 91475821491586967040940882914063, 126, [(slice072_000_0, false)]⟩
theorem ok072_0000 : run table072 450988251091396489482277609267003392 554834188262093042052887535851405312 0 job072_0000 = true := by decide +kernel

def job072_0001 : Job table072 :=
  ⟨Adaptive.basis0001, some columns072_000, values072% Adaptive.basis0001, 0, (0,0,1), 91437616057997177713910759904800, 126, [(slice072_000_0, false)]⟩
theorem ok072_0001 : run table072 450988251091396489482277609267003392 554834188262093042052887535851405312 0 job072_0001 = true := by decide +kernel

def job072_0002 : Job table072 :=
  ⟨Adaptive.basis0223, some columns072_000, values072% Adaptive.basis0223, 0, (0,0,1), 91288934232694442418892388564390, 126, [(slice072_000_0, false)]⟩
theorem ok072_0002 : run table072 450988251091396489482277609267003392 554834188262093042052887535851405312 0 job072_0002 = true := by decide +kernel

def job072_0003 : Job table072 :=
  ⟨Adaptive.basis0027, some columns072_000, values072% Adaptive.basis0027, 0, (0,0,1), 91214736664268149705269628341708, 129, [(slice072_000_0, false)]⟩
theorem ok072_0003 : run table072 450988251091396489482277609267003392 554834188262093042052887535851405312 0 job072_0003 = true := by decide +kernel

def job072_0004 : Job table072 :=
  ⟨Adaptive.basis0002, some columns072_000, values072% Adaptive.basis0002, 0, (0,0,1), 14452960118190430851988466513594217, 145, [(slice072_000_0, false)]⟩
theorem ok072_0004 : run table072 450988251091396489482277609267003392 554834188262093042052887535851405312 0 job072_0004 = true := by decide +kernel

def job072_0005 : Job table072 :=
  ⟨Adaptive.basis0003, some columns072_000, values072% Adaptive.basis0003, 0, (0,0,1), 22672886662841463969737966539411082, 152, [(slice072_000_0, true)]⟩
theorem ok072_0005 : run table072 450988251091396489482277609267003392 554834188262093042052887535851405312 0 job072_0005 = true := by decide +kernel


end Stage7C.Sign
