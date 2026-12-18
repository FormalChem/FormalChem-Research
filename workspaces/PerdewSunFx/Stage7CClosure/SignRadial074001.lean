import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.SignBasis003
import Stage7CClosure.SignColumns074000
import Stage7CClosure.SignWindows074000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job074_0006 : Job table074 :=
  ⟨Adaptive.basis0004, some columns074_000, values074% Adaptive.basis0004, 0, (0,0,1), 27340822322158086579665135249388025, 159, [(slice074_000_0, false)]⟩
theorem ok074_0006 : run table074 658680125432789594623497462435807232 762526062603486147194107389020209152 0 job074_0006 = true := by decide +kernel

def job074_0007 : Job table074 :=
  ⟨Adaptive.basis0005, some columns074_000, values074% Adaptive.basis0005, 0, (0,0,1), 26629786610116225431326094303094182, 171, [(slice074_000_0, false)]⟩
theorem ok074_0007 : run table074 658680125432789594623497462435807232 762526062603486147194107389020209152 0 job074_0007 = true := by decide +kernel

def job074_0008 : Job table074 :=
  ⟨Adaptive.basis0006, some columns074_000, values074% Adaptive.basis0006, 0, (0,0,1), 24593175893932697961130379466288337, 237, [(slice074_000_0, false)]⟩
theorem ok074_0008 : run table074 658680125432789594623497462435807232 762526062603486147194107389020209152 0 job074_0008 = true := by decide +kernel

def job074_0009 : Job table074 :=
  ⟨Adaptive.basis0007, some columns074_000, values074% Adaptive.basis0007, 0, (0,0,1), 20952263483719065550414322351739340, 259, [(slice074_000_0, false)]⟩
theorem ok074_0009 : run table074 658680125432789594623497462435807232 762526062603486147194107389020209152 0 job074_0009 = true := by decide +kernel

def job074_0010 : Job table074 :=
  ⟨Adaptive.basis0008, some columns074_000, values074% Adaptive.basis0008, 0, (0,0,1), 7792341172510913922505092877040886, 416, [(slice074_000_0, true)]⟩
theorem ok074_0010 : run table074 658680125432789594623497462435807232 762526062603486147194107389020209152 0 job074_0010 = true := by decide +kernel

def job074_0011 : Job table074 :=
  ⟨radial0020, some columns074_000, values074% radial0020, 0, (0,0,1), 237797260367007335656934101368124, 929, [(slice074_000_0, true)]⟩
theorem ok074_0011 : run table074 658680125432789594623497462435807232 762526062603486147194107389020209152 0 job074_0011 = true := by decide +kernel


end Stage7C.Sign
