import Stage7CClosure.AdaptiveBasis020
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.AdaptiveBasis104
import Stage7CClosure.SignBasis016
import Stage7CClosure.SignBasis018
import Stage7CClosure.SignColumns066000
import Stage7CClosure.SignColumns066012
import Stage7CClosure.SignColumns066013
import Stage7CClosure.SignWindows066001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job066_0168 : Job table066 :=
  ⟨Adaptive.basis0625, some columns066_050, values066% Adaptive.basis0625, 0, (0,0,1), 1338463083879067871259306, 1989, [(slice066_001_0, false)]⟩
theorem ok066_0168 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0168 = true := by decide +kernel

def job066_0169 : Job table066 :=
  ⟨Adaptive.basis0121, some columns066_051, values066% Adaptive.basis0121, 0, (0,0,1), 1337971170703768949882879, 1989, [(slice066_001_0, false)]⟩
theorem ok066_0169 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0169 = true := by decide +kernel

def job066_0170 : Job table066 :=
  ⟨radial0109, some columns066_052, values066% radial0109, 0, (0,0,1), 1337479257528470028506453, 1989, [(slice066_001_0, false)]⟩
theorem ok066_0170 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0170 = true := by decide +kernel

def job066_0171 : Job table066 :=
  ⟨Adaptive.basis0342, some columns066_053, values066% Adaptive.basis0342, 0, (0,0,1), 1336495431177872185753599, 1989, [(slice066_001_0, false)]⟩
theorem ok066_0171 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0171 = true := by decide +kernel

def job066_0172 : Job table066 :=
  ⟨Adaptive.basis0487, some columns066_054, values066% Adaptive.basis0487, 0, (0,0,1), 1335511604827274343000746, 1989, [(slice066_001_0, false)]⟩
theorem ok066_0172 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0172 = true := by decide +kernel

def job066_0173 : Job table066 :=
  ⟨radial0101, some columns066_000, values066% radial0101, 0, (0,0,1), 1334527778476676500247893, 1989, [(slice066_001_0, false)]⟩
theorem ok066_0173 : run table066 144642736437841659398978325843017728 170604220730515797541630807489118208 0 job066_0173 = true := by decide +kernel


end Stage7C.Sign
