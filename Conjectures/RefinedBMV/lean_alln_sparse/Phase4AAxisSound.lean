import BivariateTailSound
import Phase4AAxisBase

namespace RefinedBMV.AllNCubic.Interior

/- Numerics for the two inequalities in AxisComparison, before coercion to the reals. -/
namespace Phase4ARatio

def encode (a : Axis) : NumericAxis := ⟨a.rate,a.step,a.degree⟩

local instance : Coe Axis NumericAxis := ⟨encode⟩

@[simp] private theorem encode_step (a : Axis) : (encode a).step = a.step := rfl
@[simp] private theorem encode_degree (a : Axis) : (encode a).degree = a.degree := rfl
@[simp] private theorem encode_rate (a : Axis) : (encode a).rate = a.rate := rfl

private theorem base_cast (a : Axis) (s : Nat) : (base a s : ℝ) = a.base s := by
  norm_num [base,Axis.base,encode]

private theorem lo_cast (a : Axis) (s : Nat) :
    (lo a s : ℝ) = a.base s - (1/22:ℝ)*((a.step:ℝ)+a.degree) := by
  norm_num [lo,base_cast]

private theorem gap_cast (p a : Axis) (s k : Nat) :
    (gap p a s k : ℝ) = loss (p.base s) (a.base s) p.step a.step (1/22) k := by
  simp [gap,loss,base_cast]

private theorem rho_cast (p a : Axis) (s k : Nat) :
    (rho p a s k : ℝ) = 1-loss (p.base s) (a.base s) p.step a.step (1/22) k / p.base s := by
  simp [rho,gap_cast,base_cast]

private theorem coupled_cast (K : Nat) (p a : Axis) (s : Nat) :
    (coupled K p a s : ℝ) = axisBound K a.degree p.degree (rho p a s (p.degree-a.degree))
      (p.base s) (p.base s-(1/22:ℝ)*((p.step:ℝ)+p.degree)) := by
  by_cases h : a.degree ≤ p.degree <;> simp [coupled,axisBound,h,base_cast,lo_cast]

private theorem raised_cast (K : Nat) (p a : Axis) (s : Nat) :
    (raised K p a s : ℝ) = differenceBound K a.degree p.degree (rho p a s 0) (p.base s) (1/22) := by
  simp [raised,differenceBound,base_cast]

theorem sound {useRaised : Bool} {K s : Nat} {a p : Axis} {r : ℚ}
    (hc : check useRaised K s a p r = true) :
    AxisComparison K a p s (1/22) (r:ℝ) := by
  cases useRaised with
  | false =>
    simp only [check,Bool.false_eq_true,ite_false,decide_eq_true_eq] at hc
    obtain ⟨ord,hp,ha,hg,hr,slope,hbound⟩ := hc
    apply AxisComparison.coupled ord
    · rw [← lo_cast]; exact_mod_cast hp
    · rw [← lo_cast]; exact_mod_cast ha
    · rw [← gap_cast]; exact_mod_cast hg
    · exact rho_cast p a s _
    · exact_mod_cast hr
    · intro h; exact_mod_cast slope h
    · rw [← coupled_cast]; exact_mod_cast hbound
  | true =>
    simp only [check,ite_true,decide_eq_true_eq] at hc
    obtain ⟨ord,deg,hp,ha,hg,hr,hbound⟩ := hc
    apply AxisComparison.raised ord deg
    · rw [← lo_cast]; exact_mod_cast hp
    · rw [← lo_cast]; exact_mod_cast ha
    · rw [← gap_cast]; exact_mod_cast hg
    · exact rho_cast p a s _
    · exact_mod_cast hr
    · rw [← raised_cast]; exact_mod_cast hbound

end Phase4ARatio
end RefinedBMV.AllNCubic.Interior
