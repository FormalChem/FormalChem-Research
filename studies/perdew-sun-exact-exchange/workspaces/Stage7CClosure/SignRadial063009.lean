import Stage7CClosure.AdaptiveBasis025
import Stage7CClosure.AdaptiveBasis044
import Stage7CClosure.SignBasis004
import Stage7CClosure.SignColumns063004
import Stage7CClosure.SignColumns063005
import Stage7CClosure.SignWindows063001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job063_0054 : Job table063 :=
  ⟨radial0027, some columns063_019, values063% radial0027, 0, (0,0,1), 29914434536892509461559940, 1950, [(slice063_001_0, false)]⟩
theorem ok063_0054 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0054 = true := by decide +kernel

def job063_0055 : Job table063 :=
  ⟨radial0028, some columns063_020, values063% radial0028, 0, (0,0,1), 52280264122655902722516278, 1951, [(slice063_001_0, false)]⟩
theorem ok063_0055 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0055 = true := by decide +kernel

def job063_0056 : Job table063 :=
  ⟨Adaptive.basis0269, some columns063_020, values063% Adaptive.basis0269, 0, (0,0,1), 52649113702802377275186614, 1953, [(slice063_001_0, false)]⟩
theorem ok063_0056 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0056 = true := by decide +kernel

def job063_0057 : Job table063 :=
  ⟨radial0029, some columns063_021, values063% radial0029, 0, (0,0,1), 40002600556948723969853187, 1954, [(slice063_001_0, false)]⟩
theorem ok063_0057 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0057 = true := by decide +kernel

def job063_0058 : Job table063 :=
  ⟨Adaptive.basis0154, some columns063_021, values063% Adaptive.basis0154, 0, (0,0,1), 33231374963950012786518752, 1955, [(slice063_001_0, false)]⟩
theorem ok063_0058 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0058 = true := by decide +kernel

def job063_0059 : Job table063 :=
  ⟨Adaptive.basis0155, some columns063_022, values063% Adaptive.basis0155, 0, (0,0,1), 104560127113922928170676692, 1957, [(slice063_001_0, false)]⟩
theorem ok063_0059 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0059 = true := by decide +kernel


end Stage7C.Sign
