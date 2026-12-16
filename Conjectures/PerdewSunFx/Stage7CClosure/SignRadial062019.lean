import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis036
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.SignColumns062000
import Stage7CClosure.SignWindows062000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job062_0114 : Job table062 :=
  ⟨Adaptive.basis0344, some columns062_000, values062% Adaptive.basis0344, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice062_000_0, false)]⟩
theorem ok062_0114 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0114 = true := by decide +kernel

def job062_0115 : Job table062 :=
  ⟨Adaptive.basis0221, some columns062_000, values062% Adaptive.basis0221, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice062_000_0, false)]⟩
theorem ok062_0115 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0115 = true := by decide +kernel

def job062_0116 : Job table062 :=
  ⟨Adaptive.basis0345, some columns062_000, values062% Adaptive.basis0345, 0, (0,0,1), 1092117337183406346906282, 1991, [(slice062_000_0, false)]⟩
theorem ok062_0116 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0116 = true := by decide +kernel

def job062_0117 : Job table062 :=
  ⟨Adaptive.basis0491, some columns062_000, values062% Adaptive.basis0491, 0, (0,0,1), 815662132665412533354495, 1991, [(slice062_000_0, false)]⟩
theorem ok062_0117 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0117 = true := by decide +kernel

def job062_0118 : Job table062 :=
  ⟨Adaptive.basis0222, some columns062_000, values062% Adaptive.basis0222, 0, (0,0,1), 262751723629424906250922, 1991, [(slice062_000_0, false)]⟩
theorem ok062_0118 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0118 = true := by decide +kernel

def job062_0119 : Job table062 :=
  ⟨Adaptive.basis0132, some columns062_000, values062% Adaptive.basis0132, 0, (0,0,1), 4722366482869645213695, 1992, [(slice062_000_0, false)]⟩
theorem ok062_0119 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0119 = true := by decide +kernel


end Stage7C.Sign
