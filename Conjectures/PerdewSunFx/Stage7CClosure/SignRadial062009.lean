import Stage7CClosure.AdaptiveBasis009
import Stage7CClosure.AdaptiveBasis010
import Stage7CClosure.AdaptiveBasis025
import Stage7CClosure.SignBasis005
import Stage7CClosure.SignColumns062005
import Stage7CClosure.SignColumns062006
import Stage7CClosure.SignWindows062000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job062_0054 : Job table062 :=
  ⟨Adaptive.basis0154, some columns062_021, values062% Adaptive.basis0154, 0, (0,0,1), 61812162386179289716419672, 1955, [(slice062_000_0, false)]⟩
theorem ok062_0054 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0054 = true := by decide +kernel

def job062_0055 : Job table062 :=
  ⟨radial0030, some columns062_022, values062% radial0030, 0, (0,0,1), 3932787078332678755731435, 1957, [(slice062_000_0, false)]⟩
theorem ok062_0055 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0055 = true := by decide +kernel

def job062_0056 : Job table062 :=
  ⟨Adaptive.basis0058, some columns062_023, values062% Adaptive.basis0058, 0, (0,0,1), 21520325630221924799893819, 1958, [(slice062_000_0, false)]⟩
theorem ok062_0056 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0056 = true := by decide +kernel

def job062_0057 : Job table062 :=
  ⟨Adaptive.basis0059, some columns062_023, values062% Adaptive.basis0059, 0, (0,0,1), 37755618044627823712609769, 1959, [(slice062_000_0, false)]⟩
theorem ok062_0057 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0057 = true := by decide +kernel

def job062_0058 : Job table062 :=
  ⟨Adaptive.basis0060, some columns062_024, values062% Adaptive.basis0060, 0, (0,0,1), 48358428554673768840465514, 1960, [(slice062_000_0, false)]⟩
theorem ok062_0058 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0058 = true := by decide +kernel

def job062_0059 : Job table062 :=
  ⟨Adaptive.basis0061, some columns062_024, values062% Adaptive.basis0061, 0, (0,0,1), 48454009446427382931946645, 1962, [(slice062_000_0, false)]⟩
theorem ok062_0059 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0059 = true := by decide +kernel


end Stage7C.Sign
