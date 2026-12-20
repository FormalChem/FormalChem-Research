import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis082
import Stage7CClosure.SignColumns062000
import Stage7CClosure.SignWindows062000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job062_0120 : Job table062 :=
  ⟨Adaptive.basis0133, some columns062_000, values062% Adaptive.basis0133, 0, (0,0,1), 4722366482869645213695, 1992, [(slice062_000_0, false)]⟩
theorem ok062_0120 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0120 = true := by decide +kernel

def job062_0121 : Job table062 :=
  ⟨Adaptive.basis0346, some columns062_000, values062% Adaptive.basis0346, 0, (0,0,1), 4722366482869645213695, 1992, [(slice062_000_0, false)]⟩
theorem ok062_0121 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0121 = true := by decide +kernel

def job062_0122 : Job table062 :=
  ⟨Adaptive.basis0134, some columns062_000, values062% Adaptive.basis0134, 0, (0,0,1), 4722366482869645213695, 1992, [(slice062_000_0, false)]⟩
theorem ok062_0122 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0122 = true := by decide +kernel

def job062_0123 : Job table062 :=
  ⟨Adaptive.basis0135, some columns062_000, values062% Adaptive.basis0135, 0, (0,0,1), 4722366482869645213695, 1992, [(slice062_000_0, false)]⟩
theorem ok062_0123 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0123 = true := by decide +kernel

def job062_0124 : Job table062 :=
  ⟨Adaptive.basis0492, some columns062_000, values062% Adaptive.basis0492, 0, (0,0,1), 4722366482869645213695, 1993, [(slice062_000_0, false)]⟩
theorem ok062_0124 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0124 = true := by decide +kernel

def job062_0125 : Job table062 :=
  ⟨Adaptive.basis0136, some columns062_000, values062% Adaptive.basis0136, 0, (0,0,1), 4722366482869645213695, 1993, [(slice062_000_0, false)]⟩
theorem ok062_0125 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0125 = true := by decide +kernel


end Stage7C.Sign
