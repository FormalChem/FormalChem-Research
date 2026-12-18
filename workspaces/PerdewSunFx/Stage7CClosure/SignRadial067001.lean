import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.SignBasis003
import Stage7CClosure.SignColumns067000
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0006 : Job table067 :=
  ⟨Adaptive.basis0004, some columns067_000, values067% Adaptive.basis0004, 0, (0,0,1), 27340822322158086579665135249388025, 159, [(slice067_001_0, false)]⟩
theorem ok067_0006 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0006 = true := by decide +kernel

def job067_0007 : Job table067 :=
  ⟨Adaptive.basis0005, some columns067_000, values067% Adaptive.basis0005, 0, (0,0,1), 26629786610116225431326094303094182, 171, [(slice067_001_0, false)]⟩
theorem ok067_0007 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0007 = true := by decide +kernel

def job067_0008 : Job table067 :=
  ⟨Adaptive.basis0006, some columns067_000, values067% Adaptive.basis0006, 0, (0,0,1), 24593175893932697961130379466288337, 237, [(slice067_001_0, false)]⟩
theorem ok067_0008 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0008 = true := by decide +kernel

def job067_0009 : Job table067 :=
  ⟨Adaptive.basis0007, some columns067_000, values067% Adaptive.basis0007, 0, (0,0,1), 20952263483719065550414322351739340, 259, [(slice067_001_0, false)]⟩
theorem ok067_0009 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0009 = true := by decide +kernel

def job067_0010 : Job table067 :=
  ⟨Adaptive.basis0008, some columns067_000, values067% Adaptive.basis0008, 0, (0,0,1), 7792341172510913922505092877040886, 416, [(slice067_001_0, true)]⟩
theorem ok067_0010 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0010 = true := by decide +kernel

def job067_0011 : Job table067 :=
  ⟨radial0020, some columns067_000, values067% radial0020, 0, (0,0,1), 399076854419989291047024097575777, 929, [(slice067_001_0, true)]⟩
theorem ok067_0011 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0011 = true := by decide +kernel


end Stage7C.Sign
