import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis004
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.SignColumns077000
import Stage7CClosure.SignWindows077000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job077_0000 : Job table077 :=
  ⟨Adaptive.basis0001, some columns077_000, values077% Adaptive.basis0001, 0, (0,0,1), 91392450855300060587489508967636, 126, [(slice077_000_0, true)]⟩
theorem ok077_0000 : run table077 1157140623852133046962425110040936448 1364832498193526152103644963209740288 0 job077_0000 = true := by decide +kernel

def job077_0001 : Job table077 :=
  ⟨Adaptive.basis0223, some columns077_000, values077% Adaptive.basis0223, 0, (0,0,1), 91019496276361022584462194706141, 126, [(slice077_000_0, true)]⟩
theorem ok077_0001 : run table077 1157140623852133046962425110040936448 1364832498193526152103644963209740288 0 job077_0001 = true := by decide +kernel

def job077_0002 : Job table077 :=
  ⟨Adaptive.basis0027, some columns077_000, values077% Adaptive.basis0027, 0, (0,0,1), 91112899297446657206554903875943, 129, [(slice077_000_0, true)]⟩
theorem ok077_0002 : run table077 1157140623852133046962425110040936448 1364832498193526152103644963209740288 0 job077_0002 = true := by decide +kernel

def job077_0003 : Job table077 :=
  ⟨Adaptive.basis0002, some columns077_000, values077% Adaptive.basis0002, 0, (0,0,1), 14452960118190430851988466513594217, 145, [(slice077_000_0, true)]⟩
theorem ok077_0003 : run table077 1157140623852133046962425110040936448 1364832498193526152103644963209740288 0 job077_0003 = true := by decide +kernel

def job077_0004 : Job table077 :=
  ⟨Adaptive.basis0003, some columns077_000, values077% Adaptive.basis0003, 0, (0,0,1), 22672886662841463969737966539411082, 152, [(slice077_000_0, true)]⟩
theorem ok077_0004 : run table077 1157140623852133046962425110040936448 1364832498193526152103644963209740288 0 job077_0004 = true := by decide +kernel

def job077_0005 : Job table077 :=
  ⟨Adaptive.basis0004, some columns077_000, values077% Adaptive.basis0004, 0, (0,0,1), 27340822322158086579665135249388025, 159, [(slice077_000_0, true)]⟩
theorem ok077_0005 : run table077 1157140623852133046962425110040936448 1364832498193526152103644963209740288 0 job077_0005 = true := by decide +kernel


end Stage7C.Sign
