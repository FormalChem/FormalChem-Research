import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.SignColumns080000
import Stage7CClosure.SignWindows080000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job080_0000 : Job table080 :=
  ⟨Adaptive.basis0002, some columns080_000, values080% Adaptive.basis0002, 0, (0,0,1), 14452960118190430851988466513594217, 145, [(slice080_000_0, true)]⟩
theorem ok080_0000 : run table080 2112523245822541330612036434617434112 2527906994505327540894476140955041792 0 job080_0000 = true := by decide +kernel

def job080_0001 : Job table080 :=
  ⟨Adaptive.basis0003, some columns080_000, values080% Adaptive.basis0003, 0, (0,0,1), 22672886662841463969737966539411082, 152, [(slice080_000_0, true)]⟩
theorem ok080_0001 : run table080 2112523245822541330612036434617434112 2527906994505327540894476140955041792 0 job080_0001 = true := by decide +kernel

def job080_0002 : Job table080 :=
  ⟨Adaptive.basis0004, some columns080_000, values080% Adaptive.basis0004, 0, (0,0,1), 27340822322158086579665135249388025, 159, [(slice080_000_0, true)]⟩
theorem ok080_0002 : run table080 2112523245822541330612036434617434112 2527906994505327540894476140955041792 0 job080_0002 = true := by decide +kernel

def job080_0003 : Job table080 :=
  ⟨Adaptive.basis0005, some columns080_000, values080% Adaptive.basis0005, 0, (0,0,1), 26629786610116225431326094303094182, 171, [(slice080_000_0, true)]⟩
theorem ok080_0003 : run table080 2112523245822541330612036434617434112 2527906994505327540894476140955041792 0 job080_0003 = true := by decide +kernel


end Stage7C.Sign
