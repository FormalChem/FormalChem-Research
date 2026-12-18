import Stage7CClosure.SignBasis008
import Stage7CClosure.SignBasis010
import Stage7CClosure.SignBasis011
import Stage7CClosure.SignBasis013
import Stage7CClosure.SignColumns066001
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0030 : Job table066 :=
  ⟨radial0079, some columns066_005, values066% radial0079, 0, (0,0,1), 2041465193784671872542806728, 1903, [(slice066_001_0, false)]⟩
theorem ok066_0030 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0030 = true := by decide +kernel

def job066_0031 : Job table066 :=
  ⟨radial0080, some columns066_005, values066% radial0080, 0, (0,0,1), 1911370872420987806823868329, 1906, [(slice066_001_0, false)]⟩
theorem ok066_0031 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0031 = true := by decide +kernel

def job066_0032 : Job table066 :=
  ⟨radial0081, some columns066_005, values066% radial0081, 0, (0,0,1), 1604876980185894437765083003, 1908, [(slice066_001_0, false)]⟩
theorem ok066_0032 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0032 = true := by decide +kernel

def job066_0033 : Job table066 :=
  ⟨radial0065, some columns066_006, values066% radial0065, 0, (0,0,1), 997291096724257279250597233, 1910, [(slice066_001_0, false)]⟩
theorem ok066_0033 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0033 = true := by decide +kernel

def job066_0034 : Job table066 :=
  ⟨radial0066, some columns066_006, values066% radial0066, 0, (0,0,1), 900895801696966643667334211, 1913, [(slice066_001_0, false)]⟩
theorem ok066_0034 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0034 = true := by decide +kernel

def job066_0035 : Job table066 :=
  ⟨radial0048, some columns066_007, values066% radial0048, 0, (0,0,1), 584319346184037249586237864, 1915, [(slice066_001_0, false)]⟩
theorem ok066_0035 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0035 = true := by decide +kernel


end Stage7C.Sign
