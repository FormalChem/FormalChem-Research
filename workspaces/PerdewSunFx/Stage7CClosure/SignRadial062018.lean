import Stage7CClosure.AdaptiveBasis021
import Stage7CClosure.AdaptiveBasis036
import Stage7CClosure.AdaptiveBasis093
import Stage7CClosure.AdaptiveBasis104
import Stage7CClosure.SignColumns062000
import Stage7CClosure.SignWindows062000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job062_0108 : Job table062 :=
  ⟨Adaptive.basis0561, some columns062_000, values062% Adaptive.basis0561, 0, (0,0,1), 1334527778476676500247893, 1989, [(slice062_000_0, false)]⟩
theorem ok062_0108 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0108 = true := by decide +kernel

def job062_0109 : Job table062 :=
  ⟨Adaptive.basis0626, some columns062_000, values062% Adaptive.basis0626, 0, (0,0,1), 1334035865301377578871466, 1989, [(slice062_000_0, false)]⟩
theorem ok062_0109 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0109 = true := by decide +kernel

def job062_0110 : Job table062 :=
  ⟨Adaptive.basis0627, some columns062_000, values062% Adaptive.basis0627, 0, (0,0,1), 1333543952126078657495039, 1989, [(slice062_000_0, false)]⟩
theorem ok062_0110 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0110 = true := by decide +kernel

def job062_0111 : Job table062 :=
  ⟨Adaptive.basis0220, some columns062_000, values062% Adaptive.basis0220, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice062_000_0, false)]⟩
theorem ok062_0111 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0111 = true := by decide +kernel

def job062_0112 : Job table062 :=
  ⟨Adaptive.basis0128, some columns062_000, values062% Adaptive.basis0128, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice062_000_0, false)]⟩
theorem ok062_0112 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0112 = true := by decide +kernel

def job062_0113 : Job table062 :=
  ⟨Adaptive.basis0129, some columns062_000, values062% Adaptive.basis0129, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice062_000_0, false)]⟩
theorem ok062_0113 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0113 = true := by decide +kernel


end Stage7C.Sign
