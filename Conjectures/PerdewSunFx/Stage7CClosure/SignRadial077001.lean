import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.SignColumns077000
import Stage7CClosure.SignWindows077000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job077_0006 : Job table077 :=
  ⟨Adaptive.basis0005, some columns077_000, values077% Adaptive.basis0005, 0, (0,0,1), 26629786610116225431326094303094182, 171, [(slice077_000_0, true)]⟩
theorem ok077_0006 : run table077 1157140623852133046962425110040936448 1364832498193526152103644963209740288 0 job077_0006 = true := by decide +kernel

def job077_0007 : Job table077 :=
  ⟨Adaptive.basis0006, some columns077_000, values077% Adaptive.basis0006, 0, (0,0,1), 24593175893932697961130379466288337, 237, [(slice077_000_0, true)]⟩
theorem ok077_0007 : run table077 1157140623852133046962425110040936448 1364832498193526152103644963209740288 0 job077_0007 = true := by decide +kernel

def job077_0008 : Job table077 :=
  ⟨Adaptive.basis0007, some columns077_000, values077% Adaptive.basis0007, 0, (0,0,1), 20952263483719065550414322351739340, 259, [(slice077_000_0, true)]⟩
theorem ok077_0008 : run table077 1157140623852133046962425110040936448 1364832498193526152103644963209740288 0 job077_0008 = true := by decide +kernel

def job077_0009 : Job table077 :=
  ⟨Adaptive.basis0008, some columns077_000, values077% Adaptive.basis0008, 0, (0,0,1), 7792341172510913922505092877040886, 416, [(slice077_000_0, true)]⟩
theorem ok077_0009 : run table077 1157140623852133046962425110040936448 1364832498193526152103644963209740288 0 job077_0009 = true := by decide +kernel


end Stage7C.Sign
