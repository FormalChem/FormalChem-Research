import Stage7CClosure.AdaptiveBasis024
import Stage7CClosure.AdaptiveBasis040
import Stage7CClosure.SignColumns062003
import Stage7CClosure.SignWindows062000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job062_0036 : Job table062 :=
  ⟨Adaptive.basis0241, some columns062_012, values062% Adaptive.basis0241, 0, (0,0,1), 75261481813628597893250675, 1933, [(slice062_000_0, false)]⟩
theorem ok062_0036 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0036 = true := by decide +kernel

def job062_0037 : Job table062 :=
  ⟨Adaptive.basis0242, some columns062_012, values062% Adaptive.basis0242, 0, (0,0,1), 81640202295443608768876214, 1933, [(slice062_000_0, false)]⟩
theorem ok062_0037 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0037 = true := by decide +kernel

def job062_0038 : Job table062 :=
  ⟨Adaptive.basis0145, some columns062_013, values062% Adaptive.basis0145, 0, (0,0,1), 82522663243834627326925626, 1934, [(slice062_000_0, false)]⟩
theorem ok062_0038 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0038 = true := by decide +kernel

def job062_0039 : Job table062 :=
  ⟨Adaptive.basis0146, some columns062_013, values062% Adaptive.basis0146, 0, (0,0,1), 86758487723956663370084412, 1935, [(slice062_000_0, false)]⟩
theorem ok062_0039 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0039 = true := by decide +kernel

def job062_0040 : Job table062 :=
  ⟨Adaptive.basis0147, some columns062_014, values062% Adaptive.basis0147, 0, (0,0,1), 88399626259356172390687483, 1936, [(slice062_000_0, false)]⟩
theorem ok062_0040 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0040 = true := by decide +kernel

def job062_0041 : Job table062 :=
  ⟨Adaptive.basis0148, some columns062_014, values062% Adaptive.basis0148, 0, (0,0,1), 95061563412870212551849789, 1937, [(slice062_000_0, false)]⟩
theorem ok062_0041 : run table062 69354431989086658785286129069326336 82335174135423727856612369892376576 0 job062_0041 = true := by decide +kernel


end Stage7C.Sign
