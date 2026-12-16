import Stage7CClosure.AdaptiveBasis000
import Stage7CClosure.AdaptiveBasis004
import Stage7CClosure.AdaptiveBasis037
import Stage7CClosure.SignColumns075000
import Stage7CClosure.SignWindows075000

namespace Stage7C.Sign
open Signed Factored Adaptive
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def job075_0000 : Job table075 :=
  ⟨Adaptive.basis0001, some columns075_000, values075% Adaptive.basis0001, 0, (0,0,1), 91383493067933523288513288652105, 126, [(slice075_000_0, true)]⟩
theorem ok075_0000 : run table075 762526062603486147194107389020209152 949448749510739941821205256872132608 0 job075_0000 = true := by decide +kernel

def job075_0001 : Job table075 :=
  ⟨Adaptive.basis0223, some columns075_000, values075% Adaptive.basis0223, 0, (0,0,1), 90968265811404324640671744139965, 126, [(slice075_000_0, true)]⟩
theorem ok075_0001 : run table075 762526062603486147194107389020209152 949448749510739941821205256872132608 0 job075_0001 = true := by decide +kernel

def job075_0002 : Job table075 :=
  ⟨Adaptive.basis0027, some columns075_000, values075% Adaptive.basis0027, 0, (0,0,1), 91104908998025475282124537554924, 129, [(slice075_000_0, true)]⟩
theorem ok075_0002 : run table075 762526062603486147194107389020209152 949448749510739941821205256872132608 0 job075_0002 = true := by decide +kernel

def job075_0003 : Job table075 :=
  ⟨Adaptive.basis0002, some columns075_000, values075% Adaptive.basis0002, 0, (0,0,1), 14452960118190430851988466513594217, 145, [(slice075_000_0, true)]⟩
theorem ok075_0003 : run table075 762526062603486147194107389020209152 949448749510739941821205256872132608 0 job075_0003 = true := by decide +kernel

def job075_0004 : Job table075 :=
  ⟨Adaptive.basis0003, some columns075_000, values075% Adaptive.basis0003, 0, (0,0,1), 22672886662841463969737966539411082, 152, [(slice075_000_0, true)]⟩
theorem ok075_0004 : run table075 762526062603486147194107389020209152 949448749510739941821205256872132608 0 job075_0004 = true := by decide +kernel

def job075_0005 : Job table075 :=
  ⟨Adaptive.basis0004, some columns075_000, values075% Adaptive.basis0004, 0, (0,0,1), 27340822322158086579665135249388025, 159, [(slice075_000_0, true)]⟩
theorem ok075_0005 : run table075 762526062603486147194107389020209152 949448749510739941821205256872132608 0 job075_0005 = true := by decide +kernel


end Stage7C.Sign
