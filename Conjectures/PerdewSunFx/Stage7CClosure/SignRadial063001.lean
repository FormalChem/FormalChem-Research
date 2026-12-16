import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.SignColumns063000
import Stage7CClosure.SignWindows063001

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job063_0006 : Job table063 :=
  ⟨Adaptive.basis0004, some columns063_000, values063% Adaptive.basis0004, 0, (0,0,1), 27340822322158086579665135249388025, 159, [(slice063_001_0, true)]⟩
theorem ok063_0006 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0006 = true := by decide +kernel

def job063_0007 : Job table063 :=
  ⟨Adaptive.basis0005, some columns063_000, values063% Adaptive.basis0005, 0, (0,0,1), 26629786610116225431326094303094182, 171, [(slice063_001_0, true)]⟩
theorem ok063_0007 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0007 = true := by decide +kernel

def job063_0008 : Job table063 :=
  ⟨Adaptive.basis0006, some columns063_000, values063% Adaptive.basis0006, 0, (0,0,1), 24593175893932697961130379466288337, 237, [(slice063_001_0, false)]⟩
theorem ok063_0008 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0008 = true := by decide +kernel

def job063_0009 : Job table063 :=
  ⟨Adaptive.basis0007, some columns063_000, values063% Adaptive.basis0007, 0, (0,0,1), 20952263483719065550414322351739340, 259, [(slice063_001_0, false)]⟩
theorem ok063_0009 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0009 = true := by decide +kernel

def job063_0010 : Job table063 :=
  ⟨Adaptive.basis0008, some columns063_000, values063% Adaptive.basis0008, 0, (0,0,1), 7792341172510913922505092877040886, 416, [(slice063_001_0, true)]⟩
theorem ok063_0010 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0010 = true := by decide +kernel

def job063_0011 : Job table063 :=
  ⟨Adaptive.basis0009, some columns063_000, values063% Adaptive.basis0009, 0, (0,0,1), 10226833774382931107287189276766, 1292, [(slice063_001_0, false)]⟩
theorem ok063_0011 : run table063 82335174135423727856612369892376576 95315916281760796927938610715426816 0 job063_0011 = true := by decide +kernel


end Stage7C.Sign
