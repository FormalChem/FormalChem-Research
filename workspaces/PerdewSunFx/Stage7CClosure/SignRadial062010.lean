import Stage7CClosure.AdaptiveBasis010
import Stage7CClosure.SignBasis005
import Stage7CClosure.SignBasis006
import Stage7CClosure.SignColumns062006
import Stage7CClosure.SignWindows062000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job062_0060 : Job table062 :=
  ⟨Adaptive.basis0062, some columns062_025, values062% Adaptive.basis0062, 0, (0,0,1), 35611633452323155308456208, 1963, [(slice062_000_0, false)]⟩
theorem ok062_0060 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0060 = true := by decide +kernel

def job062_0061 : Job table062 :=
  ⟨Adaptive.basis0063, some columns062_025, values062% Adaptive.basis0063, 0, (0,0,1), 37766940721495136318360562, 1964, [(slice062_000_0, false)]⟩
theorem ok062_0061 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0061 = true := by decide +kernel

def job062_0062 : Job table062 :=
  ⟨radial0040, some columns062_026, values062% radial0040, 0, (0,0,1), 2706115562697350225332721, 1965, [(slice062_000_0, false)]⟩
theorem ok062_0062 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0062 = true := by decide +kernel

def job062_0063 : Job table062 :=
  ⟨Adaptive.basis0065, some columns062_026, values062% Adaptive.basis0065, 0, (0,0,1), 21800819645590074353449441, 1966, [(slice062_000_0, false)]⟩
theorem ok062_0063 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0063 = true := by decide +kernel

def job062_0064 : Job table062 :=
  ⟨radial0031, some columns062_026, values062% radial0031, 0, (0,0,1), 35470690391874404868382548, 1967, [(slice062_000_0, false)]⟩
theorem ok062_0064 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0064 = true := by decide +kernel

def job062_0065 : Job table062 :=
  ⟨radial0032, some columns062_027, values062% radial0032, 0, (0,0,1), 70923132841438245245238064, 1969, [(slice062_000_0, false)]⟩
theorem ok062_0065 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0065 = true := by decide +kernel


end Stage7C.Sign
