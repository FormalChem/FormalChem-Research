import Stage7CClosure.AdaptiveBasis097
import Stage7CClosure.SignBasis003
import Stage7CClosure.SignBasis013
import Stage7CClosure.SignBasis017
import Stage7CClosure.SignColumns066000
import Stage7CClosure.SignColumns066001
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0024 : Job table066 :=
  ⟨radial0021, some columns066_003, values066% radial0021, 0, (0,0,1), 6939924044888438509022554928, 1889, [(slice066_001_0, true)]⟩
theorem ok066_0024 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0024 = true := by decide +kernel

def job066_0025 : Job table066 :=
  ⟨radial0103, some columns066_003, values066% radial0103, 0, (0,0,1), 6397049971095989862079703787, 1892, [(slice066_001_0, true)]⟩
theorem ok066_0025 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0025 = true := by decide +kernel

def job066_0026 : Job table066 :=
  ⟨radial0104, some columns066_004, values066% radial0104, 0, (0,0,1), 5616193182533108971432449337, 1893, [(slice066_001_0, true)]⟩
theorem ok066_0026 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0026 = true := by decide +kernel

def job066_0027 : Job table066 :=
  ⟨Adaptive.basis0583, some columns066_004, values066% Adaptive.basis0583, 0, (0,0,1), 1283431101880040568457023960, 1895, [(slice066_001_0, true)]⟩
theorem ok066_0027 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0027 = true := by decide +kernel

def job066_0028 : Job table066 :=
  ⟨Adaptive.basis0584, some columns066_004, values066% Adaptive.basis0584, 0, (0,0,1), 2262046643343356577757341727, 1898, [(slice066_001_0, true)]⟩
theorem ok066_0028 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0028 = true := by decide +kernel

def job066_0029 : Job table066 :=
  ⟨radial0078, some columns066_004, values066% radial0078, 0, (0,0,1), 2373612448574768536956034901, 1900, [(slice066_001_0, true)]⟩
theorem ok066_0029 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0029 = true := by decide +kernel


end Stage7C.Sign
