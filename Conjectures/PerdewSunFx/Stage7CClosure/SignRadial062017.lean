import Stage7CClosure.AdaptiveBasis020
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.AdaptiveBasis093
import Stage7CClosure.AdaptiveBasis104
import Stage7CClosure.SignColumns062012
import Stage7CClosure.SignColumns062013
import Stage7CClosure.SignWindows062000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job062_0102 : Job table062 :=
  ⟨Adaptive.basis0625, some columns062_048, values062% Adaptive.basis0625, 0, (0,0,1), 1338463083879067871259306, 1989, [(slice062_000_0, false)]⟩
theorem ok062_0102 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0102 = true := by decide +kernel

def job062_0103 : Job table062 :=
  ⟨Adaptive.basis0121, some columns062_049, values062% Adaptive.basis0121, 0, (0,0,1), 1337971170703768949882879, 1989, [(slice062_000_0, false)]⟩
theorem ok062_0103 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0103 = true := by decide +kernel

def job062_0104 : Job table062 :=
  ⟨Adaptive.basis0486, some columns062_050, values062% Adaptive.basis0486, 0, (0,0,1), 1337479257528470028506453, 1989, [(slice062_000_0, false)]⟩
theorem ok062_0104 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0104 = true := by decide +kernel

def job062_0105 : Job table062 :=
  ⟨Adaptive.basis0559, some columns062_051, values062% Adaptive.basis0559, 0, (0,0,1), 1336987344353171107130026, 1989, [(slice062_000_0, false)]⟩
theorem ok062_0105 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0105 = true := by decide +kernel

def job062_0106 : Job table062 :=
  ⟨Adaptive.basis0342, some columns062_052, values062% Adaptive.basis0342, 0, (0,0,1), 1044531349077051494159981, 1989, [(slice062_000_0, false)]⟩
theorem ok062_0106 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0106 = true := by decide +kernel

def job062_0107 : Job table062 :=
  ⟨Adaptive.basis0487, some columns062_053, values062% Adaptive.basis0487, 0, (0,0,1), 1335511604827274343000746, 1989, [(slice062_000_0, false)]⟩
theorem ok062_0107 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0107 = true := by decide +kernel


end Stage7C.Sign
