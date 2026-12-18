import PerdewSunSchurPSD.M1MellinCertDataLow

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace PerdewSunSchurPSD.MellinInterval.Low

def t0 := 7*Q/10
def u0 := 6718*Q/10000
def step := Q/10^13
def active : Panel := ⟨⟨t0,t0+step⟩,⟨u0,u0+2*step⟩⟩
def split : Cover := .splitU (u0+step) .leaf .leaf

theorem active_ok : split.all residual.check active = true := by decide +kernel

theorem active_bound {t u : ℝ} (ht : NHas active.t t) (hu : NHas active.u u) :
    residual.val t u ≤ 0 := certified_panel residual split active active_ok ht hu

end PerdewSunSchurPSD.MellinInterval.Low
