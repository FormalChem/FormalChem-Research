module

public import FormalChemResearch.CatalysisHopfERK.Branch

@[expose] public section
noncomputable section

namespace CatalysisHopfERK.ERK
open Chemlib.Kinetics
set_option maxHeartbeats 4000000

namespace Branch
open RatesCurve Polynomial
variable {s f u : ℝ} {m : ℕ} {k : Rates (Fin 18)}

theorem properties (hk : Active k) (h : (curve k).Regular m)
    (hs : 0 < s) (hf : 0 < f) (hu : 0 < u) :
    let x := state k s f u
    IsPos x ∧ Balance k x ∧ (totals x).1 = s ∧ (totals x).2.2 = f ∧ x 1 = u*x 2 := by
  obtain ⟨hz,hw,eq⟩ := z_spec h hs hf hu
  refine ⟨profile_pos hk hu hz hw,assembled_balance (satisfies hk hu) hz,?_,?_,rfl⟩
  · unfold state
    generalize w (curve k) s f u = W at eq ⊢
    generalize z (curve k) s f u = Z at hz eq ⊢
    simp only [curve,eval_add,eval_mul,eval_X,eval_C] at eq
    norm_num [totals,assemble,profile]
    field_simp
    simp only [div_eq_mul_inv] at eq ⊢
    linarith
  · have hb := h.bp u hu.le
    have e := mul_div_cancel₀ (f-z (curve k) s f u) hb.ne'
    change (curve k).β.eval u * w (curve k) s f u = _ at e
    simp only [curve,eval_add] at e
    norm_num [state,totals,assemble,profile,curve]
    linarith

theorem continuous_state (h : (curve k).Regular m)
    (hs : 0 < s) (hf : 0 < f) (hu : 0 < u) : ContinuousAt (state k s f) u := by
  have ha := h.ap u hu.le
  have hb := h.bp u hu.le
  have hz := (z_spec h hs hf hu).1
  have cz : ContinuousAt (z (curve k) s f) u := by
    unfold z root
    fun_prop (disch := positivity)
  have cw : ContinuousAt (w (curve k) s f) u :=
    (continuousAt_const.sub cz).div (curve k).β.continuous.continuousAt hb.ne'
  apply continuousAt_pi.mpr
  intro i
  fin_cases i <;> norm_num [state,assemble,profile] <;>
    fun_prop (disch := first | positivity | exact hz.ne' | exact hu.ne')

end Branch

end CatalysisHopfERK.ERK
