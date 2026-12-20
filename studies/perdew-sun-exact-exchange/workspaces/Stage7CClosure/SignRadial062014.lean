import Stage7CClosure.AdaptiveBasis054
import Stage7CClosure.AdaptiveBasis076
import Stage7CClosure.SignColumns062008
import Stage7CClosure.SignColumns062009
import Stage7CClosure.SignWindows062000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job062_0084 : Job table062 :=
  ⟨Adaptive.basis0325, some columns062_033, values062% Adaptive.basis0325, 0, (0,0,1), 1317254561320143114090259, 1988, [(slice062_000_0, false)]⟩
theorem ok062_0084 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0084 = true := by decide +kernel

def job062_0085 : Job table062 :=
  ⟨Adaptive.basis0326, some columns062_034, values062% Adaptive.basis0326, 0, (0,0,1), 40055613882735208673525140, 1988, [(slice062_000_0, false)]⟩
theorem ok062_0085 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0085 = true := by decide +kernel

def job062_0086 : Job table062 :=
  ⟨Adaptive.basis0457, some columns062_035, values062% Adaptive.basis0457, 0, (0,0,1), 51266074701171966423870011, 1988, [(slice062_000_0, false)]⟩
theorem ok062_0086 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0086 = true := by decide +kernel

def job062_0087 : Job table062 :=
  ⟨Adaptive.basis0458, some columns062_036, values062% Adaptive.basis0458, 0, (0,0,1), 53122518004916854865391289, 1988, [(slice062_000_0, false)]⟩
theorem ok062_0087 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0087 = true := by decide +kernel

def job062_0088 : Job table062 :=
  ⟨Adaptive.basis0459, some columns062_037, values062% Adaptive.basis0459, 0, (0,0,1), 54656796106329835214932990, 1988, [(slice062_000_0, false)]⟩
theorem ok062_0088 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0088 = true := by decide +kernel

def job062_0089 : Job table062 :=
  ⟨Adaptive.basis0460, some columns062_038, values062% Adaptive.basis0460, 0, (0,0,1), 54982625976485713376722505, 1988, [(slice062_000_0, false)]⟩
theorem ok062_0089 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0089 = true := by decide +kernel


end Stage7C.Sign
