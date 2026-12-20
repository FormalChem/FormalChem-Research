import Stage7CClosure.AdaptiveBasis092
import Stage7CClosure.AdaptiveBasis103
import Stage7CClosure.SignBasis006
import Stage7CClosure.SignBasis007
import Stage7CClosure.SignColumns062009
import Stage7CClosure.SignColumns062010
import Stage7CClosure.SignWindows062000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job062_0090 : Job table062 :=
  ⟨radial0046, some columns062_039, values062% radial0046, 0, (0,0,1), 53115517390587975420994884, 1988, [(slice062_000_0, false)]⟩
theorem ok062_0090 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0090 = true := by decide +kernel

def job062_0091 : Job table062 :=
  ⟨radial0047, some columns062_040, values062% radial0047, 0, (0,0,1), 48123453019119042069101505, 1988, [(slice062_000_0, false)]⟩
theorem ok062_0091 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0091 = true := by decide +kernel

def job062_0092 : Job table062 :=
  ⟨Adaptive.basis0552, some columns062_041, values062% Adaptive.basis0552, 0, (0,0,1), 36401173161943194289808035, 1988, [(slice062_000_0, false)]⟩
theorem ok062_0092 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0092 = true := by decide +kernel

def job062_0093 : Job table062 :=
  ⟨Adaptive.basis0620, some columns062_042, values062% Adaptive.basis0620, 0, (0,0,1), 9768642437752858919734223, 1988, [(slice062_000_0, false)]⟩
theorem ok062_0093 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0093 = true := by decide +kernel

def job062_0094 : Job table062 :=
  ⟨Adaptive.basis0621, some columns062_042, values062% Adaptive.basis0621, 0, (0,0,1), 8121366990465877960566144, 1988, [(slice062_000_0, false)]⟩
theorem ok062_0094 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0094 = true := by decide +kernel

def job062_0095 : Job table062 :=
  ⟨radial0038, some columns062_043, values062% radial0038, 0, (0,0,1), 1333273176227605094506963, 1988, [(slice062_000_0, false)]⟩
theorem ok062_0095 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0095 = true := by decide +kernel


end Stage7C.Sign
