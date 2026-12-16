import Stage7CClosure.AdaptiveBasis092
import Stage7CClosure.SignBasis007
import Stage7CClosure.SignBasis009
import Stage7CClosure.SignColumns063010
import Stage7CClosure.SignColumns063011
import Stage7CClosure.SignWindows063001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job063_0102 : Job table063 :=
  ⟨radial0047, some columns063_041, values063% radial0047, 0, (0,0,1), 40366060313917787490624098, 1988, [(slice063_001_0, false)]⟩
theorem ok063_0102 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0102 = true := by decide +kernel

def job063_0103 : Job table063 :=
  ⟨Adaptive.basis0552, some columns063_042, values063% Adaptive.basis0552, 0, (0,0,1), 28248786940567587809104207, 1988, [(slice063_001_0, false)]⟩
theorem ok063_0103 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0103 = true := by decide +kernel

def job063_0104 : Job table063 :=
  ⟨radial0055, some columns063_043, values063% radial0055, 0, (0,0,1), 26948445930886331929862896, 1988, [(slice063_001_0, false)]⟩
theorem ok063_0104 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0104 = true := by decide +kernel

def job063_0105 : Job table063 :=
  ⟨radial0056, some columns063_043, values063% radial0056, 0, (0,0,1), 26622491000871010996212494, 1988, [(slice063_001_0, false)]⟩
theorem ok063_0105 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0105 = true := by decide +kernel

def job063_0106 : Job table063 :=
  ⟨radial0057, some columns063_043, values063% radial0057, 0, (0,0,1), 18514370298652372674963046, 1988, [(slice063_001_0, false)]⟩
theorem ok063_0106 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0106 = true := by decide +kernel

def job063_0107 : Job table063 :=
  ⟨radial0058, some columns063_044, values063% radial0058, 0, (0,0,1), 7939027934866354064194253, 1988, [(slice063_001_0, false)]⟩
theorem ok063_0107 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0107 = true := by decide +kernel


end Stage7C.Sign
