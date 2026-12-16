import Stage7CClosure.AdaptiveBasis020
import Stage7CClosure.AdaptiveBasis057
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.SignBasis016
import Stage7CClosure.SignBasis017
import Stage7CClosure.SignBasis018
import Stage7CClosure.SignColumns067000
import Stage7CClosure.SignColumns067012
import Stage7CClosure.SignColumns067013
import Stage7CClosure.SignWindows067001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job067_0174 : Job table067 :=
  ⟨Adaptive.basis0121, some columns067_051, values067% Adaptive.basis0121, 0, (0,0,1), 1337971170703768949882879, 1989, [(slice067_001_0, false)]⟩
theorem ok067_0174 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0174 = true := by decide +kernel

def job067_0175 : Job table067 :=
  ⟨radial0109, some columns067_052, values067% radial0109, 0, (0,0,1), 1337479257528470028506453, 1989, [(slice067_001_0, false)]⟩
theorem ok067_0175 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0175 = true := by decide +kernel

def job067_0176 : Job table067 :=
  ⟨Adaptive.basis0342, some columns067_053, values067% Adaptive.basis0342, 0, (0,0,1), 1336495431177872185753599, 1989, [(slice067_001_0, false)]⟩
theorem ok067_0176 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0176 = true := by decide +kernel

def job067_0177 : Job table067 :=
  ⟨Adaptive.basis0487, some columns067_054, values067% Adaptive.basis0487, 0, (0,0,1), 1335511604827274343000746, 1989, [(slice067_001_0, false)]⟩
theorem ok067_0177 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0177 = true := by decide +kernel

def job067_0178 : Job table067 :=
  ⟨radial0101, some columns067_000, values067% radial0101, 0, (0,0,1), 1334527778476676500247893, 1989, [(slice067_001_0, false)]⟩
theorem ok067_0178 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0178 = true := by decide +kernel

def job067_0179 : Job table067 :=
  ⟨radial0102, some columns067_000, values067% radial0102, 0, (0,0,1), 1333543952126078657495039, 1989, [(slice067_001_0, false)]⟩
theorem ok067_0179 : run table067 170604220730515797541630807489118208 212142595598794418569874778122878976 0 job067_0179 = true := by decide +kernel


end Stage7C.Sign
