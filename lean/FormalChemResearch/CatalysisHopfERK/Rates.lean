module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import FormalChemResearch.CatalysisHopfERK.Ranks

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.FeliuKaihnsa
open Chemlib.Kinetics
set_option maxHeartbeats 4000000
open Matrix Polynomial

open Filter Topology

theorem invert_rate (g : ℝ → ℝ) {p d : ℝ} (h : g p = 1)
    (hd : HasStrictDerivAt g d p) (hn : d ≠ 0) :
    ∃ r : ℝ → ℝ, r 1 = p ∧ HasDerivAt r d⁻¹ 1 ∧ ∀ᶠ m in 𝓝 1, g (r m) = m := by
  rw [← h]
  exact ⟨hd.localInverse _ _ _ hn,(hd.eventually_left_inverse hn).self_of_nhds,
    (hd.to_localInverse hn).hasDerivAt,hd.eventually_right_inverse hn⟩

def rate5 (s : ℝ) := -(s^3+5*s^2+s)/(5*s^2+10)
def rate4 (s : ℝ) := (29*s^2-2)/(s^3*(29-2*s))
def coord (s : ℝ) := (29-2*s)/(29*s^2-2)
def alpha4 (s : ℝ) := (s-1)*(377*s^3+377*s^2+315*s-4)/(42*(29*s^2-2))
def beta4 (s : ℝ) := -s*(116*s^3-841*s^2-16*s+174)/(21*(29*s^2-2))
def rates4 (m : ℝ) : Rates (Fin 4) := ![m,2/29,29/21,16/609]
def rates5 (m : ℝ) : Rates (Fin 5) := ![2,m,5/3,3,10/3]
def species4 (s : ℝ) : V := ![coord s,s,29/2*coord s*s^2]
def species5 (m : ℝ) : V := ![1/m,1/m,3/(5*m^2)]

theorem rate5_deriv : HasStrictDerivAt rate5 (-101/510) (-10) := by
  have hd : ContDiffAt ℝ 1 rate5 (-10) := by unfold rate5; fun_prop (disch := norm_num)
  have e : deriv rate5 (-10) = (-101/510) := by
    unfold rate5
    simp (disch := first | fun_prop | norm_num) [deriv_fun_div,deriv_fun_mul,deriv_fun_pow,
      deriv_fun_add,deriv_id'',deriv_const']
    norm_num
  rw [← e]
  exact hd.hasStrictDerivAt_deriv one_ne_zero

theorem rate4_deriv : HasStrictDerivAt rate4 (-7/9) 1 := by
  have hd : ContDiffAt ℝ 1 rate4 1 := by unfold rate4; fun_prop (disch := norm_num)
  have e : deriv rate4 1 = (-7/9) := by
    unfold rate4
    simp (disch := first | fun_prop | norm_num) [deriv_fun_div,deriv_fun_mul,deriv_fun_pow,
      deriv_fun_sub,deriv_id'',deriv_const']
    norm_num
  rw [← e]
  exact hd.hasStrictDerivAt_deriv one_ne_zero

theorem alpha4_deriv : HasStrictDerivAt alpha4 (355/378) 1 := by
  have hd : ContDiffAt ℝ 1 alpha4 1 := by unfold alpha4; fun_prop (disch := norm_num)
  have e : deriv alpha4 1 = (355/378) := by
    unfold alpha4
    simp (disch := first | fun_prop | norm_num) [deriv_fun_div,deriv_fun_mul,deriv_fun_pow,
      deriv_fun_add,deriv_fun_sub,deriv_id'',deriv_const']
    norm_num
  rw [← e]
  exact hd.hasStrictDerivAt_deriv one_ne_zero

end CatalysisHopfERK.FeliuKaihnsa
