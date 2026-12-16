import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.SignColumns062000
import Stage7CClosure.SignWindows062000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job062_0006 : Job table062 :=
  ⟨Adaptive.basis0004, some columns062_000, values062% Adaptive.basis0004, 0, (0,0,1), 27340822322158086579665135249388025, 159, [(slice062_000_0, true)]⟩
theorem ok062_0006 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0006 = true := by decide +kernel

def job062_0007 : Job table062 :=
  ⟨Adaptive.basis0005, some columns062_000, values062% Adaptive.basis0005, 0, (0,0,1), 26629786610116225431326094303094182, 171, [(slice062_000_0, true)]⟩
theorem ok062_0007 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0007 = true := by decide +kernel

def job062_0008 : Job table062 :=
  ⟨Adaptive.basis0006, some columns062_000, values062% Adaptive.basis0006, 0, (0,0,1), 24593175893932697961130379466288337, 237, [(slice062_000_0, true)]⟩
theorem ok062_0008 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0008 = true := by decide +kernel

def job062_0009 : Job table062 :=
  ⟨Adaptive.basis0007, some columns062_000, values062% Adaptive.basis0007, 0, (0,0,1), 20952263483719065550414322351739340, 259, [(slice062_000_0, true)]⟩
theorem ok062_0009 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0009 = true := by decide +kernel

def job062_0010 : Job table062 :=
  ⟨Adaptive.basis0008, some columns062_000, values062% Adaptive.basis0008, 0, (0,0,1), 7792341172510913922505092877040886, 416, [(slice062_000_0, true)]⟩
theorem ok062_0010 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0010 = true := by decide +kernel

def job062_0011 : Job table062 :=
  ⟨Adaptive.basis0009, some columns062_000, values062% Adaptive.basis0009, 0, (0,0,1), 10226833774382931107287189276766, 1292, [(slice062_000_0, false)]⟩
theorem ok062_0011 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0011 = true := by decide +kernel


end Stage7C.Sign
