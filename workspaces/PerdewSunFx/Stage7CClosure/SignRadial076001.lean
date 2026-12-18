import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis001
import Stage7CClosure.SignColumns076000
import Stage7CClosure.SignWindows076000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job076_0006 : Job table076 :=
  ⟨Adaptive.basis0005, some columns076_000, values076% Adaptive.basis0005, 0, (0,0,1), 26629786610116225431326094303094182, 171, [(slice076_000_0, true)]⟩
theorem ok076_0006 : run table076 949448749510739941821205256872132608 1157140623852133046962425110040936448 0 job076_0006 = true := by decide +kernel

def job076_0007 : Job table076 :=
  ⟨Adaptive.basis0006, some columns076_000, values076% Adaptive.basis0006, 0, (0,0,1), 24593175893932697961130379466288337, 237, [(slice076_000_0, true)]⟩
theorem ok076_0007 : run table076 949448749510739941821205256872132608 1157140623852133046962425110040936448 0 job076_0007 = true := by decide +kernel

def job076_0008 : Job table076 :=
  ⟨Adaptive.basis0007, some columns076_000, values076% Adaptive.basis0007, 0, (0,0,1), 20952263483719065550414322351739340, 259, [(slice076_000_0, true)]⟩
theorem ok076_0008 : run table076 949448749510739941821205256872132608 1157140623852133046962425110040936448 0 job076_0008 = true := by decide +kernel

def job076_0009 : Job table076 :=
  ⟨Adaptive.basis0008, some columns076_000, values076% Adaptive.basis0008, 0, (0,0,1), 7792341172510913922505092877040886, 416, [(slice076_000_0, true)]⟩
theorem ok076_0009 : run table076 949448749510739941821205256872132608 1157140623852133046962425110040936448 0 job076_0009 = true := by decide +kernel


end Stage7C.Sign
