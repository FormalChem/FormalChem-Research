import Stage7CClosure.AdaptiveBasis021
import Stage7CClosure.AdaptiveBasis036
import Stage7CClosure.AdaptiveBasis081
import Stage7CClosure.AdaptiveBasis093
import Stage7CClosure.AdaptiveBasis104
import Stage7CClosure.SignColumns063000
import Stage7CClosure.SignColumns063013
import Stage7CClosure.SignWindows063001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job063_0120 : Job table063 :=
  ⟨Adaptive.basis0487, some columns063_054, values063% Adaptive.basis0487, 0, (0,0,1), 1335511604827274343000746, 1989, [(slice063_001_0, false)]⟩
theorem ok063_0120 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0120 = true := by decide +kernel

def job063_0121 : Job table063 :=
  ⟨Adaptive.basis0561, some columns063_000, values063% Adaptive.basis0561, 0, (0,0,1), 1334527778476676500247893, 1989, [(slice063_001_0, false)]⟩
theorem ok063_0121 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0121 = true := by decide +kernel

def job063_0122 : Job table063 :=
  ⟨Adaptive.basis0626, some columns063_000, values063% Adaptive.basis0626, 0, (0,0,1), 1334035865301377578871466, 1989, [(slice063_001_0, false)]⟩
theorem ok063_0122 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0122 = true := by decide +kernel

def job063_0123 : Job table063 :=
  ⟨Adaptive.basis0627, some columns063_000, values063% Adaptive.basis0627, 0, (0,0,1), 1333543952126078657495039, 1989, [(slice063_001_0, false)]⟩
theorem ok063_0123 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0123 = true := by decide +kernel

def job063_0124 : Job table063 :=
  ⟨Adaptive.basis0220, some columns063_000, values063% Adaptive.basis0220, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice063_001_0, false)]⟩
theorem ok063_0124 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0124 = true := by decide +kernel

def job063_0125 : Job table063 :=
  ⟨Adaptive.basis0128, some columns063_000, values063% Adaptive.basis0128, 0, (0,0,1), 1331707348169239950262271, 1990, [(slice063_001_0, false)]⟩
theorem ok063_0125 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0125 = true := by decide +kernel


end Stage7C.Sign
