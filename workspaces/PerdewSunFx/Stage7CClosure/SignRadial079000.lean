import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.SignBasis047
import Stage7CClosure.SignColumns079000
import Stage7CClosure.SignWindows079000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job079_0000 : Job table079 :=
  ⟨Adaptive.basis0002, some columns079_000, values079% Adaptive.basis0002, 0, (0,0,1), 14452960118190430851988466513594217, 145, [(slice079_000_0, true)]⟩
theorem ok079_0000 : run table079 1697139497139755120329596728279826432 2112523245822541330612036434617434112 0 job079_0000 = true := by decide +kernel

def job079_0001 : Job table079 :=
  ⟨Adaptive.basis0003, some columns079_000, values079% Adaptive.basis0003, 0, (0,0,1), 22672886662841463969737966539411082, 152, [(slice079_000_0, true)]⟩
theorem ok079_0001 : run table079 1697139497139755120329596728279826432 2112523245822541330612036434617434112 0 job079_0001 = true := by decide +kernel

def job079_0002 : Job table079 :=
  ⟨Adaptive.basis0004, some columns079_000, values079% Adaptive.basis0004, 0, (0,0,1), 27340822322158086579665135249388025, 159, [(slice079_000_0, true)]⟩
theorem ok079_0002 : run table079 1697139497139755120329596728279826432 2112523245822541330612036434617434112 0 job079_0002 = true := by decide +kernel

def job079_0003 : Job table079 :=
  ⟨Adaptive.basis0005, some columns079_000, values079% Adaptive.basis0005, 0, (0,0,1), 26629786610116225431326094303094182, 171, [(slice079_000_0, true)]⟩
theorem ok079_0003 : run table079 1697139497139755120329596728279826432 2112523245822541330612036434617434112 0 job079_0003 = true := by decide +kernel

def job079_0004 : Job table079 :=
  ⟨radial0282, some columns079_000, values079% radial0282, 0, (0,0,1), 24371598557311109360825034572034341, 222, [(slice079_000_0, true)]⟩
theorem ok079_0004 : run table079 1697139497139755120329596728279826432 2112523245822541330612036434617434112 0 job079_0004 = true := by decide +kernel

def job079_0005 : Job table079 :=
  ⟨Adaptive.basis0006, some columns079_000, values079% Adaptive.basis0006, 0, (0,0,1), 24593175893932697961130379466288337, 237, [(slice079_000_0, true)]⟩
theorem ok079_0005 : run table079 1697139497139755120329596728279826432 2112523245822541330612036434617434112 0 job079_0005 = true := by decide +kernel


end Stage7C.Sign
