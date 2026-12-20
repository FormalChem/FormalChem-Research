import Stage7CClosure.AdaptiveBasis004
import Stage7CClosure.AdaptiveBasis022
import Stage7CClosure.AdaptiveBasis023
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.SignColumns062000
import Stage7CClosure.SignWindows062000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job062_0126 : Job table062 :=
  ⟨Adaptive.basis0137, some columns062_000, values062% Adaptive.basis0137, 0, (0,0,1), 4722366482869645213695, 1993, [(slice062_000_0, false)]⟩
theorem ok062_0126 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0126 = true := by decide +kernel

def job062_0127 : Job table062 :=
  ⟨Adaptive.basis0138, some columns062_000, values062% Adaptive.basis0138, 0, (0,0,1), 4722366482869645213695, 1993, [(slice062_000_0, false)]⟩
theorem ok062_0127 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0127 = true := by decide +kernel

def job062_0128 : Job table062 :=
  ⟨Adaptive.basis0347, some columns062_000, values062% Adaptive.basis0347, 0, (0,0,1), 4722366482869645213695, 1994, [(slice062_000_0, false)]⟩
theorem ok062_0128 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0128 = true := by decide +kernel

def job062_0129 : Job table062 :=
  ⟨Adaptive.basis0139, some columns062_000, values062% Adaptive.basis0139, 0, (0,0,1), 4722366482869645213695, 1994, [(slice062_000_0, false)]⟩
theorem ok062_0129 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0129 = true := by decide +kernel

def job062_0130 : Job table062 :=
  ⟨Adaptive.basis0026, some columns062_000, values062% Adaptive.basis0026, 0, (0,0,1), 2164420973715005636607, 1995, [(slice062_000_0, false)]⟩
theorem ok062_0130 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0130 = true := by decide +kernel

def part062_0131 : Part table062 := (139810112, 0, (0,0,1), .inr [(slice062_000_0, false)])
theorem ok062_0131 : check table062 69354431989086658785286129069326336 82335174135423727856612369892376576 134217728 0 part062_0131 = true := by decide +kernel


end Stage7C.Sign
