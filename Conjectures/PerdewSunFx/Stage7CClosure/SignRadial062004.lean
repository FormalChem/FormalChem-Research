import Stage7CClosure.AdaptiveBasis023
import Stage7CClosure.AdaptiveBasis058
import Stage7CClosure.AdaptiveBasis106
import Stage7CClosure.SignBasis004
import Stage7CClosure.SignColumns062002
import Stage7CClosure.SignWindows062000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job062_0024 : Job table062 :=
  ⟨Adaptive.basis0351, some columns062_008, values062% Adaptive.basis0351, 0, (0,0,1), 87851154985993420721565030, 1921, [(slice062_000_0, false)]⟩
theorem ok062_0024 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0024 = true := by decide +kernel

def job062_0025 : Job table062 :=
  ⟨Adaptive.basis0352, some columns062_008, values062% Adaptive.basis0352, 0, (0,0,1), 66996249069368810398697155, 1922, [(slice062_000_0, false)]⟩
theorem ok062_0025 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0025 = true := by decide +kernel

def job062_0026 : Job table062 :=
  ⟨Adaptive.basis0141, some columns062_009, values062% Adaptive.basis0141, 0, (0,0,1), 43983267580585483410189671, 1923, [(slice062_000_0, false)]⟩
theorem ok062_0026 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0026 = true := by decide +kernel

def job062_0027 : Job table062 :=
  ⟨Adaptive.basis0142, some columns062_009, values062% Adaptive.basis0142, 0, (0,0,1), 59597356224620186690791764, 1924, [(slice062_000_0, false)]⟩
theorem ok062_0027 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0027 = true := by decide +kernel

def job062_0028 : Job table062 :=
  ⟨Adaptive.basis0641, some columns062_010, values062% Adaptive.basis0641, 0, (0,0,1), 95678159062939988431921625, 1925, [(slice062_000_0, false)]⟩
theorem ok062_0028 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0028 = true := by decide +kernel

def job062_0029 : Job table062 :=
  ⟨radial0025, some columns062_010, values062% radial0025, 0, (0,0,1), 93532620258561225087421910, 1926, [(slice062_000_0, false)]⟩
theorem ok062_0029 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0029 = true := by decide +kernel


end Stage7C.Sign
