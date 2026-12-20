import Stage7CClosure.AdaptiveBasis007
import Stage7CClosure.AdaptiveBasis097
import Stage7CClosure.SignBasis003
import Stage7CClosure.SignBasis004
import Stage7CClosure.SignColumns062001
import Stage7CClosure.SignColumns062002
import Stage7CClosure.SignWindows062000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job062_0018 : Job table062 :=
  ⟨Adaptive.basis0584, some columns062_004, values062% Adaptive.basis0584, 0, (0,0,1), 4373111597402633037315811980, 1898, [(slice062_000_0, true)]⟩
theorem ok062_0018 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0018 = true := by decide +kernel

def job062_0019 : Job table062 :=
  ⟨radial0023, some columns062_004, values062% radial0023, 0, (0,0,1), 2034227345345539283130617957, 1900, [(slice062_000_0, true)]⟩
theorem ok062_0019 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0019 = true := by decide +kernel

def job062_0020 : Job table062 :=
  ⟨radial0024, some columns062_005, values062% radial0024, 0, (0,0,1), 1855530386870843342951617933, 1906, [(slice062_000_0, true)]⟩
theorem ok062_0020 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0020 = true := by decide +kernel

def job062_0021 : Job table062 :=
  ⟨Adaptive.basis0585, some columns062_006, values062% Adaptive.basis0585, 0, (0,0,1), 888061379025853401082516990, 1910, [(slice062_000_0, false)]⟩
theorem ok062_0021 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0021 = true := by decide +kernel

def job062_0022 : Job table062 :=
  ⟨Adaptive.basis0586, some columns062_007, values062% Adaptive.basis0586, 0, (0,0,1), 182740256197209530154387944, 1915, [(slice062_000_0, false)]⟩
theorem ok062_0022 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0022 = true := by decide +kernel

def job062_0023 : Job table062 :=
  ⟨Adaptive.basis0042, some columns062_008, values062% Adaptive.basis0042, 0, (0,0,1), 183632894357077064130832581, 1919, [(slice062_000_0, false)]⟩
theorem ok062_0023 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0023 = true := by decide +kernel


end Stage7C.Sign
