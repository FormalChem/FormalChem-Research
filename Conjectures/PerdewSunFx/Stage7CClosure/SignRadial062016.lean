import Stage7CClosure.AdaptiveBasis034
import Stage7CClosure.AdaptiveBasis092
import Stage7CClosure.AdaptiveBasis103
import Stage7CClosure.AdaptiveBasis104
import Stage7CClosure.SignBasis006
import Stage7CClosure.SignColumns062011
import Stage7CClosure.SignWindows062000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job062_0096 : Job table062 :=
  ⟨Adaptive.basis0553, some columns062_044, values062% Adaptive.basis0553, 0, (0,0,1), 1340922649755562478141439, 1989, [(slice062_000_0, false)]⟩
theorem ok062_0096 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0096 = true := by decide +kernel

def job062_0097 : Job table062 :=
  ⟨Adaptive.basis0554, some columns062_045, values062% Adaptive.basis0554, 0, (0,0,1), 371500798934944602649331, 1989, [(slice062_000_0, false)]⟩
theorem ok062_0097 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0097 = true := by decide +kernel

def job062_0098 : Job table062 :=
  ⟨Adaptive.basis0623, some columns062_045, values062% Adaptive.basis0623, 0, (0,0,1), 1339938823404964635388586, 1989, [(slice062_000_0, false)]⟩
theorem ok062_0098 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0098 = true := by decide +kernel

def job062_0099 : Job table062 :=
  ⟨Adaptive.basis0207, some columns062_046, values062% Adaptive.basis0207, 0, (0,0,1), 1339692866817315174700373, 1989, [(slice062_000_0, false)]⟩
theorem ok062_0099 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0099 = true := by decide +kernel

def job062_0100 : Job table062 :=
  ⟨radial0039, some columns062_046, values062% radial0039, 0, (0,0,1), 1339446910229665714012159, 1989, [(slice062_000_0, false)]⟩
theorem ok062_0100 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0100 = true := by decide +kernel

def job062_0101 : Job table062 :=
  ⟨Adaptive.basis0624, some columns062_047, values062% Adaptive.basis0624, 0, (0,0,1), 1338954997054366792635733, 1989, [(slice062_000_0, false)]⟩
theorem ok062_0101 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0101 = true := by decide +kernel


end Stage7C.Sign
