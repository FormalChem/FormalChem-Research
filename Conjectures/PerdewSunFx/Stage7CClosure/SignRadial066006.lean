import Stage7CClosure.SignBasis011
import Stage7CClosure.SignBasis013
import Stage7CClosure.SignBasis014
import Stage7CClosure.SignColumns066001
import Stage7CClosure.SignColumns066002
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0036 : Job table066 :=
  ⟨radial0082, some columns066_007, values066% radial0082, 0, (0,0,1), 786039290508533895896628471, 1917, [(slice066_001_0, false)]⟩
theorem ok066_0036 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0036 = true := by decide +kernel

def job066_0037 : Job table066 :=
  ⟨radial0083, some columns066_008, values066% radial0083, 0, (0,0,1), 552878132844394161003667622, 1918, [(slice066_001_0, false)]⟩
theorem ok066_0037 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0037 = true := by decide +kernel

def job066_0038 : Job table066 :=
  ⟨radial0067, some columns066_008, values066% radial0067, 0, (0,0,1), 374523366839074524257763388, 1919, [(slice066_001_0, false)]⟩
theorem ok066_0038 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0038 = true := by decide +kernel

def job066_0039 : Job table066 :=
  ⟨radial0068, some columns066_008, values066% radial0068, 0, (0,0,1), 183632894357077064130832581, 1920, [(slice066_001_0, true)]⟩
theorem ok066_0039 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0039 = true := by decide +kernel

def job066_0040 : Job table066 :=
  ⟨radial0084, some columns066_008, values066% radial0084, 0, (0,0,1), 122082063791749884950950910, 1921, [(slice066_001_0, true)]⟩
theorem ok066_0040 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0040 = true := by decide +kernel

def job066_0041 : Job table066 :=
  ⟨radial0085, some columns066_008, values066% radial0085, 0, (0,0,1), 68709548501562971828281484, 1922, [(slice066_001_0, true)]⟩
theorem ok066_0041 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0041 = true := by decide +kernel


end Stage7C.Sign
