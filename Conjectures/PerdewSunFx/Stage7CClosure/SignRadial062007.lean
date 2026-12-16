import Stage7CClosure.AdaptiveBasis008
import Stage7CClosure.AdaptiveBasis025
import Stage7CClosure.SignColumns062003
import Stage7CClosure.SignColumns062004
import Stage7CClosure.SignWindows062000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job062_0042 : Job table062 :=
  ⟨Adaptive.basis0049, some columns062_014, values062% Adaptive.basis0049, 0, (0,0,1), 6491660627992747500099023, 1938, [(slice062_000_0, false)]⟩
theorem ok062_0042 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0042 = true := by decide +kernel

def job062_0043 : Job table062 :=
  ⟨Adaptive.basis0050, some columns062_015, values062% Adaptive.basis0050, 0, (0,0,1), 27913229924864726470133792, 1939, [(slice062_000_0, false)]⟩
theorem ok062_0043 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0043 = true := by decide +kernel

def job062_0044 : Job table062 :=
  ⟨Adaptive.basis0051, some columns062_015, values062% Adaptive.basis0051, 0, (0,0,1), 49845349515348728800830044, 1941, [(slice062_000_0, false)]⟩
theorem ok062_0044 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0044 = true := by decide +kernel

def job062_0045 : Job table062 :=
  ⟨Adaptive.basis0052, some columns062_016, values062% Adaptive.basis0052, 0, (0,0,1), 55075505538721356307829816, 1942, [(slice062_000_0, false)]⟩
theorem ok062_0045 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0045 = true := by decide +kernel

def job062_0046 : Job table062 :=
  ⟨Adaptive.basis0150, some columns062_016, values062% Adaptive.basis0150, 0, (0,0,1), 39760392339864777497838020, 1944, [(slice062_000_0, false)]⟩
theorem ok062_0046 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0046 = true := by decide +kernel

def job062_0047 : Job table062 :=
  ⟨Adaptive.basis0151, some columns062_017, values062% Adaptive.basis0151, 0, (0,0,1), 37755321375642796283584133, 1946, [(slice062_000_0, false)]⟩
theorem ok062_0047 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0047 = true := by decide +kernel


end Stage7C.Sign
