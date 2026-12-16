import Stage7CClosure.AdaptiveBasis025
import Stage7CClosure.AdaptiveBasis044
import Stage7CClosure.SignBasis004
import Stage7CClosure.SignColumns062004
import Stage7CClosure.SignColumns062005
import Stage7CClosure.SignWindows062000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job062_0048 : Job table062 :=
  ⟨Adaptive.basis0152, some columns062_018, values062% Adaptive.basis0152, 0, (0,0,1), 20486619726987513952858283, 1947, [(slice062_000_0, false)]⟩
theorem ok062_0048 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0048 = true := by decide +kernel

def job062_0049 : Job table062 :=
  ⟨Adaptive.basis0153, some columns062_019, values062% Adaptive.basis0153, 0, (0,0,1), 37379511336220259845142868, 1948, [(slice062_000_0, false)]⟩
theorem ok062_0049 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0049 = true := by decide +kernel

def job062_0050 : Job table062 :=
  ⟨radial0027, some columns062_019, values062% radial0027, 0, (0,0,1), 59694380463354677821091018, 1950, [(slice062_000_0, false)]⟩
theorem ok062_0050 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0050 = true := by decide +kernel

def job062_0051 : Job table062 :=
  ⟨radial0028, some columns062_020, values062% radial0028, 0, (0,0,1), 76609647001824786780362607, 1951, [(slice062_000_0, false)]⟩
theorem ok062_0051 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0051 = true := by decide +kernel

def job062_0052 : Job table062 :=
  ⟨Adaptive.basis0269, some columns062_020, values062% Adaptive.basis0269, 0, (0,0,1), 76553279919283171838973810, 1953, [(slice062_000_0, false)]⟩
theorem ok062_0052 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0052 = true := by decide +kernel

def job062_0053 : Job table062 :=
  ⟨radial0029, some columns062_021, values062% radial0029, 0, (0,0,1), 66962774123742388334988407, 1954, [(slice062_000_0, false)]⟩
theorem ok062_0053 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0053 = true := by decide +kernel


end Stage7C.Sign
