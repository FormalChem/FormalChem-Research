import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis004
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.SignColumns076000
import Stage7CClosure.SignWindows076000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job076_0000 : Job table076 :=
  ⟨Adaptive.basis0001, some columns076_000, values076% Adaptive.basis0001, 0, (0,0,1), 91437616057997177713910759904800, 126, [(slice076_000_0, true)]⟩
theorem ok076_0000 : run table076 949448749510739941821205256872132608 1157140623852133046962425110040936448 0 job076_0000 = true := by decide +kernel

def job076_0001 : Job table076 :=
  ⟨Adaptive.basis0223, some columns076_000, values076% Adaptive.basis0223, 0, (0,0,1), 91241952177694394271586332224048, 126, [(slice076_000_0, true)]⟩
theorem ok076_0001 : run table076 949448749510739941821205256872132608 1157140623852133046962425110040936448 0 job076_0001 = true := by decide +kernel

def job076_0002 : Job table076 :=
  ⟨Adaptive.basis0027, some columns076_000, values076% Adaptive.basis0027, 0, (0,0,1), 91214736664268149705269628341708, 129, [(slice076_000_0, true)]⟩
theorem ok076_0002 : run table076 949448749510739941821205256872132608 1157140623852133046962425110040936448 0 job076_0002 = true := by decide +kernel

def job076_0003 : Job table076 :=
  ⟨Adaptive.basis0002, some columns076_000, values076% Adaptive.basis0002, 0, (0,0,1), 14452960118190430851988466513594217, 145, [(slice076_000_0, true)]⟩
theorem ok076_0003 : run table076 949448749510739941821205256872132608 1157140623852133046962425110040936448 0 job076_0003 = true := by decide +kernel

def job076_0004 : Job table076 :=
  ⟨Adaptive.basis0003, some columns076_000, values076% Adaptive.basis0003, 0, (0,0,1), 22672886662841463969737966539411082, 152, [(slice076_000_0, true)]⟩
theorem ok076_0004 : run table076 949448749510739941821205256872132608 1157140623852133046962425110040936448 0 job076_0004 = true := by decide +kernel

def job076_0005 : Job table076 :=
  ⟨Adaptive.basis0004, some columns076_000, values076% Adaptive.basis0004, 0, (0,0,1), 27340822322158086579665135249388025, 159, [(slice076_000_0, true)]⟩
theorem ok076_0005 : run table076 949448749510739941821205256872132608 1157140623852133046962425110040936448 0 job076_0005 = true := by decide +kernel


end Stage7C.Sign
