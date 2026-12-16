import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.SignBasis046
import Stage7CClosure.SignColumns075000
import Stage7CClosure.SignWindows075000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job075_0006 : Job table075 :=
  ⟨Adaptive.basis0005, some columns075_000, values075% Adaptive.basis0005, 0, (0,0,1), 26629786610116225431326094303094182, 171, [(slice075_000_0, true)]⟩
theorem ok075_0006 : run table075 762526062603486147194107389020209152 949448749510739941821205256872132608 0 job075_0006 = true := by decide +kernel

def job075_0007 : Job table075 :=
  ⟨Adaptive.basis0006, some columns075_000, values075% Adaptive.basis0006, 0, (0,0,1), 24593175893932697961130379466288337, 237, [(slice075_000_0, true)]⟩
theorem ok075_0007 : run table075 762526062603486147194107389020209152 949448749510739941821205256872132608 0 job075_0007 = true := by decide +kernel

def job075_0008 : Job table075 :=
  ⟨Adaptive.basis0007, some columns075_000, values075% Adaptive.basis0007, 0, (0,0,1), 20952263483719065550414322351739340, 259, [(slice075_000_0, true)]⟩
theorem ok075_0008 : run table075 762526062603486147194107389020209152 949448749510739941821205256872132608 0 job075_0008 = true := by decide +kernel

def job075_0009 : Job table075 :=
  ⟨Adaptive.basis0008, some columns075_000, values075% Adaptive.basis0008, 0, (0,0,1), 7792341172510913922505092877040886, 416, [(slice075_000_0, true)]⟩
theorem ok075_0009 : run table075 762526062603486147194107389020209152 949448749510739941821205256872132608 0 job075_0009 = true := by decide +kernel

def job075_0010 : Job table075 :=
  ⟨radial0280, some columns075_000, values075% radial0280, 0, (0,0,1), 598466344561363803595949540411533, 929, [(slice075_000_0, true)]⟩
theorem ok075_0010 : run table075 762526062603486147194107389020209152 949448749510739941821205256872132608 0 job075_0010 = true := by decide +kernel

def job075_0011 : Job table075 :=
  ⟨radial0281, some columns075_000, values075% radial0281, 0, (0,0,1), 399076854419989291047024097575777, 946, [(slice075_000_0, true)]⟩
theorem ok075_0011 : run table075 762526062603486147194107389020209152 949448749510739941821205256872132608 0 job075_0011 = true := by decide +kernel


end Stage7C.Sign
