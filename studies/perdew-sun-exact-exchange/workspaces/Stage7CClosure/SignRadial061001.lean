import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.SignBasis003
import Stage7CClosure.SignColumns061000
import Stage7CClosure.SignWindows061000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job061_0006 : Job table061 :=
  ⟨Adaptive.basis0004, some columns061_000, values061% Adaptive.basis0004, 0, (0,0,1), 27340822322158086579665135249388025, 159, [(slice061_000_0, false)]⟩
theorem ok061_0006 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0006 = true := by decide +kernel

def job061_0007 : Job table061 :=
  ⟨Adaptive.basis0005, some columns061_000, values061% Adaptive.basis0005, 0, (0,0,1), 26629786610116225431326094303094182, 171, [(slice061_000_0, false)]⟩
theorem ok061_0007 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0007 = true := by decide +kernel

def job061_0008 : Job table061 :=
  ⟨Adaptive.basis0006, some columns061_000, values061% Adaptive.basis0006, 0, (0,0,1), 24593175893932697961130379466288337, 237, [(slice061_000_0, true)]⟩
theorem ok061_0008 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0008 = true := by decide +kernel

def job061_0009 : Job table061 :=
  ⟨Adaptive.basis0007, some columns061_000, values061% Adaptive.basis0007, 0, (0,0,1), 20952263483719065550414322351739340, 259, [(slice061_000_0, true)]⟩
theorem ok061_0009 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0009 = true := by decide +kernel

def job061_0010 : Job table061 :=
  ⟨Adaptive.basis0008, some columns061_000, values061% Adaptive.basis0008, 0, (0,0,1), 7792341172510913922505092877040886, 416, [(slice061_000_0, true)]⟩
theorem ok061_0010 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0010 = true := by decide +kernel

def job061_0011 : Job table061 :=
  ⟨radial0020, some columns061_000, values061% radial0020, 0, (0,0,1), 399076854419989291047024097575777, 929, [(slice061_000_0, true)]⟩
theorem ok061_0011 : run table061 56373689842749589713959888246276096 69354431989086658785286129069326336 0 job061_0011 = true := by decide +kernel


end Stage7C.Sign
