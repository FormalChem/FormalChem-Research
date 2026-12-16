import Stage7CClosure.AdaptiveBasis075
import Stage7CClosure.SignBasis007
import Stage7CClosure.SignColumns062007
import Stage7CClosure.SignColumns062008
import Stage7CClosure.SignWindows062000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job062_0078 : Job table062 :=
  ⟨radial0044, some columns062_030, values062% radial0044, 0, (0,0,1), 95040433601250955714997713, 1982, [(slice062_000_0, false)]⟩
theorem ok062_0078 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0078 = true := by decide +kernel

def job062_0079 : Job table062 :=
  ⟨radial0045, some columns062_030, values062% radial0045, 0, (0,0,1), 102800580775360472426606590, 1983, [(slice062_000_0, false)]⟩
theorem ok062_0079 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0079 = true := by decide +kernel

def job062_0080 : Job table062 :=
  ⟨Adaptive.basis0451, some columns062_030, values062% Adaptive.basis0451, 0, (0,0,1), 29069203267875972875048199, 1984, [(slice062_000_0, false)]⟩
theorem ok062_0080 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0080 = true := by decide +kernel

def job062_0081 : Job table062 :=
  ⟨Adaptive.basis0452, some columns062_030, values062% Adaptive.basis0452, 0, (0,0,1), 45625818325358962826787831, 1985, [(slice062_000_0, false)]⟩
theorem ok062_0081 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0081 = true := by decide +kernel

def job062_0082 : Job table062 :=
  ⟨Adaptive.basis0453, some columns062_031, values062% Adaptive.basis0453, 0, (0,0,1), 43527797355503145513013132, 1987, [(slice062_000_0, false)]⟩
theorem ok062_0082 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0082 = true := by decide +kernel

def job062_0083 : Job table062 :=
  ⟨Adaptive.basis0454, some columns062_032, values062% Adaptive.basis0454, 0, (0,0,1), 75129395271066216703411814, 1988, [(slice062_000_0, false)]⟩
theorem ok062_0083 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0083 = true := by decide +kernel


end Stage7C.Sign
