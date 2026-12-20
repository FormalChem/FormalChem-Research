import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.AdaptiveBasis002
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.AdaptiveBasis097
import Stage7CClosure.SignBasis000
import Stage7CClosure.SignColumns062000
import Stage7CClosure.SignColumns062001
import Stage7CClosure.SignWindows062000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job062_0012 : Job table062 :=
  ⟨radial0000, some columns062_001, values062% radial0000, 0, (0,0,1), 133393638730344513955328123357, 1435, [(slice062_000_0, false)]⟩
theorem ok062_0012 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0012 = true := by decide +kernel

def job062_0013 : Job table062 :=
  ⟨Adaptive.basis0010, some columns062_001, values062% Adaptive.basis0010, 0, (0,0,1), 1628163503744328710103952093387, 1493, [(slice062_000_0, false)]⟩
theorem ok062_0013 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0013 = true := by decide +kernel

def job062_0014 : Job table062 :=
  ⟨Adaptive.basis0011, some columns062_002, values062% Adaptive.basis0011, 0, (0,0,1), 451826150551563046255050000860, 1761, [(slice062_000_0, true)]⟩
theorem ok062_0014 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0014 = true := by decide +kernel

def job062_0015 : Job table062 :=
  ⟨Adaptive.basis0012, some columns062_003, values062% Adaptive.basis0012, 0, (0,0,1), 37067703547074226896826743992, 1887, [(slice062_000_0, false)]⟩
theorem ok062_0015 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0015 = true := by decide +kernel

def job062_0016 : Job table062 :=
  ⟨Adaptive.basis0496, some columns062_003, values062% Adaptive.basis0496, 0, (0,0,1), 23967149307024548370571975756, 1887, [(slice062_000_0, false)]⟩
theorem ok062_0016 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0016 = true := by decide +kernel

def job062_0017 : Job table062 :=
  ⟨Adaptive.basis0583, some columns062_004, values062% Adaptive.basis0583, 0, (0,0,1), 4548752030839633944464648275, 1895, [(slice062_000_0, true)]⟩
theorem ok062_0017 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0017 = true := by decide +kernel


end Stage7C.Sign
