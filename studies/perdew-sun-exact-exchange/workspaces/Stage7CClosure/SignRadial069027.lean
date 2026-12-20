import Stage7CClosure.AdaptiveBasis102
import Stage7CClosure.SignBasis019
import Stage7CClosure.SignBasis022
import Stage7CClosure.SignBasis029
import Stage7CClosure.SignColumns069008
import Stage7CClosure.SignWindows069001
import Stage7CClosure.SignWindows069005

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job069_0162 : Job table069 :=
  ⟨radial0177, some columns069_032, values069% radial0177, 0, (0,0,1), 131615607871033577747372094, 1987, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0162 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0162 = true := by decide +kernel

def job069_0163 : Job table069 :=
  ⟨Adaptive.basis0613, some columns069_033, values069% Adaptive.basis0613, 0, (0,0,1), 12859182545473673021801395, 1988, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0163 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0163 = true := by decide +kernel

def job069_0164 : Job table069 :=
  ⟨radial0118, some columns069_033, values069% radial0118, 0, (0,0,1), 105157263528201191098914022, 1988, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0164 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0164 = true := by decide +kernel

def job069_0165 : Job table069 :=
  ⟨radial0119, some columns069_034, values069% radial0119, 0, (0,0,1), 114380062467531621479025806, 1988, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0165 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0165 = true := by decide +kernel

def job069_0166 : Job table069 :=
  ⟨radial0135, some columns069_034, values069% radial0135, 0, (0,0,1), 122358471387192922542073446, 1988, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0166 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0166 = true := by decide +kernel

def job069_0167 : Job table069 :=
  ⟨radial0136, some columns069_035, values069% radial0136, 0, (0,0,1), 100747654536494102703595471, 1988, [(slice069_001_0, false), (slice069_005_0, false)]⟩
theorem ok069_0167 : run table069 264065564184142694855179741415079936 315988532769490971140484704707280896 0 job069_0167 = true := by decide +kernel


end Stage7C.Sign
