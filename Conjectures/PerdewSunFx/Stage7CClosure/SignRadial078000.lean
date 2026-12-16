import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.SignColumns078000
import Stage7CClosure.SignWindows078000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job078_0000 : Job table078 :=
  ⟨Adaptive.basis0002, some columns078_000, values078% Adaptive.basis0002, 0, (0,0,1), 14452960118190430851988466513594217, 145, [(slice078_000_0, true)]⟩
theorem ok078_0000 : run table078 1364832498193526152103644963209740288 1697139497139755120329596728279826432 0 job078_0000 = true := by decide +kernel

def job078_0001 : Job table078 :=
  ⟨Adaptive.basis0003, some columns078_000, values078% Adaptive.basis0003, 0, (0,0,1), 22672886662841463969737966539411082, 152, [(slice078_000_0, true)]⟩
theorem ok078_0001 : run table078 1364832498193526152103644963209740288 1697139497139755120329596728279826432 0 job078_0001 = true := by decide +kernel

def job078_0002 : Job table078 :=
  ⟨Adaptive.basis0004, some columns078_000, values078% Adaptive.basis0004, 0, (0,0,1), 27340822322158086579665135249388025, 159, [(slice078_000_0, true)]⟩
theorem ok078_0002 : run table078 1364832498193526152103644963209740288 1697139497139755120329596728279826432 0 job078_0002 = true := by decide +kernel

def job078_0003 : Job table078 :=
  ⟨Adaptive.basis0005, some columns078_000, values078% Adaptive.basis0005, 0, (0,0,1), 26629786610116225431326094303094182, 171, [(slice078_000_0, true)]⟩
theorem ok078_0003 : run table078 1364832498193526152103644963209740288 1697139497139755120329596728279826432 0 job078_0003 = true := by decide +kernel

def job078_0004 : Job table078 :=
  ⟨Adaptive.basis0006, some columns078_000, values078% Adaptive.basis0006, 0, (0,0,1), 24593175893932697961130379466288337, 237, [(slice078_000_0, true)]⟩
theorem ok078_0004 : run table078 1364832498193526152103644963209740288 1697139497139755120329596728279826432 0 job078_0004 = true := by decide +kernel

def job078_0005 : Job table078 :=
  ⟨Adaptive.basis0007, some columns078_000, values078% Adaptive.basis0007, 0, (0,0,1), 20952263483719065550414322351739340, 259, [(slice078_000_0, true)]⟩
theorem ok078_0005 : run table078 1364832498193526152103644963209740288 1697139497139755120329596728279826432 0 job078_0005 = true := by decide +kernel


end Stage7C.Sign
