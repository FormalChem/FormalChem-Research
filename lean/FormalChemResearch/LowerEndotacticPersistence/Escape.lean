module

public import FormalChemResearch.LowerEndotacticPersistence.Examples
public import FormalChem.Dynamics.Gronwall

@[expose] public section
noncomputable section
namespace LowerEndotacticPersistence
open Set Filter Topology Chemlib.Kinetics Chemlib.Dynamics FormalChem.Dynamics.Gronwall
open LowerEndotacticPersistence.Affine

def factor (t : ℝ) := Real.exp (2*t+t^2/2)
def escapeX (t : ℝ) := (1/2 + ∫ s in (0:ℝ)..t, factor s) / factor t

theorem escape_deriv (t : ℝ) : HasDerivAt escapeX (1-escapeX t*(2+t)) t := by
  have cf : Continuous factor := by unfold factor; fun_prop
  have df : HasDerivAt factor ((2+t)*factor t) t := by
    have d : HasDerivAt (fun s : ℝ => 2*s+s^2/2) (2+t) t := by
      convert (((hasDerivAt_id' t).const_mul 2).add
        (((hasDerivAt_id' t).pow 2).div_const 2)) using 1
      ring
    rw [mul_comm]; exact d.exp
  have di := intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 t)
    (cf.stronglyMeasurableAtFilter _ _) (cf.continuousAt (x := t))
  have hn : factor t ≠ 0 := (Real.exp_pos _).ne'
  convert (di.const_add (1/2)).div df hn using 1 <;> try rfl
  unfold escapeX
  field_simp

theorem escape_init : escapeX 0 = 1/2 := by simp [escapeX,factor]

/-- Compare the excess over a differentiable supersolution to the zero solution. -/
theorem escape_le {B d : ℝ → ℝ} (hb : 1/2 ≤ B 0)
    (hd : ∀ t ≥ 0, HasDerivAt B (d t) t) (hs : ∀ t ≥ 0, 1-B t*(2+t) ≤ d t)
    (T : ℝ) (hT : 0 ≤ T) : escapeX T ≤ B T := by
  let g (t y : ℝ) := -(2+max 0 t)*y
  have lip (t y z : ℝ) (hy : z ≤ y) : g t y - g t z ≤ 0 * (y-z) := by
    unfold g
    nlinarith [le_max_left (0:ℝ) t]
  have dd (t) (ht : 0 ≤ t) := (escape_deriv t).sub (hd t ht)
  have result := subsolution_le_comparison (u := fun t => escapeX t - B t) (v := fun _ => 0)
    (du := fun t => 1-escapeX t*(2+t)-d t) lip hT
    (fun t ht => (dd t ht.1).continuousAt.continuousWithinAt) continuousOn_const
    (fun t ht => dd t ht.1) (by
      intro t ht
      simp only [g,max_eq_right ht.1]
      linarith [hs t ht.1])
    (fun t _ => by simpa [g] using hasDerivAt_const t (0:ℝ))
    (by simpa [escape_init] using hb) T (right_mem_Icc.mpr hT)
  exact sub_nonpos.mp result

theorem escape2D_global :
    ∃ x : ℝ → Vec 2, IsGlobalForwardSolution (escape2D.massActionVF 1) ![1/2,2] x ∧
      (∀ t ≥ 0, IsPos (x t) ∧ x t 1 = 2+t ∧ x t 0 ≤ 1/2) ∧
      Tendsto (fun t => x t 0) atTop (𝓝 0) := by
  let x (t : ℝ) : Vec 2 := ![escapeX t,2+t]
  have der (t) : HasDerivAt x (escape2D.massActionVF 1 (x t)) t := by
    rw [escape2D_massAction]
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact escape_deriv t
    exact (hasDerivAt_id' t).const_add _
  have pos (t) (ht : 0 ≤ t) : 0 < escapeX t := by
    have hn := intervalIntegral.integral_nonneg ht (f := factor)
      (μ := MeasureTheory.volume) fun _ _ => (Real.exp_pos _).le
    exact div_pos (add_pos_of_pos_of_nonneg (by norm_num) hn) (Real.exp_pos _)
  refine ⟨x,⟨⟨by simp [x,escape_init],fun t _ => (der t).hasDerivWithinAt⟩,fun t _ => der t⟩,?_,?_⟩
  · intro t ht
    refine ⟨?_,rfl,escape_le (B := fun _ => 1/2) (d := fun _ => 0) le_rfl
      (fun s _ => hasDerivAt_const s _) (fun s hs => by linarith) t ht⟩
    intro i
    fin_cases i
    · exact pos t ht
    exact add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ)<2) ht
  have bound := escape_le (B := fun t => 2/(2+t)) (d := fun t => -2/(2+t)^2)
    (by norm_num) (by
      intro t ht
      have dd := (hasDerivAt_const t (2:ℝ)).div ((hasDerivAt_id' t).const_add 2) (by linarith)
      simpa only [zero_mul,sub_eq_neg_add,add_zero,mul_one] using! dd) (by
      intro t ht
      have hp : 0 < 2+t := by linarith
      rw [div_mul_cancel₀ _ hp.ne',le_div_iff₀ (by positivity)]
      nlinarith)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (2:ℝ))).div_atTop (tendsto_atTop_add_const_left _ 2 tendsto_id))
    ((eventually_ge_atTop 0).mono fun t ht => (pos t ht).le)
    ((eventually_ge_atTop 0).mono bound)

end LowerEndotacticPersistence
