import Stage7CClosure.AdaptiveBasis014
import Stage7CClosure.AdaptiveBasis015
import Stage7CClosure.SignBasis006
import Stage7CClosure.SignBasis007
import Stage7CClosure.SignColumns062007
import Stage7CClosure.SignWindows062000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job062_0072 : Job table062 :=
  ⟨radial0041, some columns062_028, values062% radial0041, 0, (0,0,1), 84729506871680864291749835, 1976, [(slice062_000_0, false)]⟩
theorem ok062_0072 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0072 = true := by decide +kernel

def job062_0073 : Job table062 :=
  ⟨radial0042, some columns062_029, values062% radial0042, 0, (0,0,1), 67709439657509887354870831, 1977, [(slice062_000_0, false)]⟩
theorem ok062_0073 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0073 = true := by decide +kernel

def job062_0074 : Job table062 :=
  ⟨radial0043, some columns062_029, values062% radial0043, 0, (0,0,1), 81678099457389017675264817, 1978, [(slice062_000_0, false)]⟩
theorem ok062_0074 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0074 = true := by decide +kernel

def job062_0075 : Job table062 :=
  ⟨Adaptive.basis0089, some columns062_029, values062% Adaptive.basis0089, 0, (0,0,1), 92718189564673240088562305, 1979, [(slice062_000_0, false)]⟩
theorem ok062_0075 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0075 = true := by decide +kernel

def job062_0076 : Job table062 :=
  ⟨Adaptive.basis0090, some columns062_029, values062% Adaptive.basis0090, 0, (0,0,1), 99604197477643014732105908, 1980, [(slice062_000_0, false)]⟩
theorem ok062_0076 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0076 = true := by decide +kernel

def job062_0077 : Job table062 :=
  ⟨Adaptive.basis0091, some columns062_029, values062% Adaptive.basis0091, 0, (0,0,1), 102255730234953011715295691, 1981, [(slice062_000_0, false)]⟩
theorem ok062_0077 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0077 = true := by decide +kernel


end Stage7C.Sign
