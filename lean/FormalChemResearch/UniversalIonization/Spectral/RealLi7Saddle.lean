module

public import FormalChemResearch.UniversalIonization.Spectral.RealLi7Cell

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 1200000


theorem li_scalar_minimum (a : ℝ) :
    IsLeast (Set.range fun μ : ℝ => μ^2/2 + 2*μ*a) (-2*a^2) := by
  refine ⟨⟨-2*a,by ring⟩,?_⟩
  rintro _ ⟨μ,rfl⟩
  nlinarith only [sq_nonneg (μ+2*a)]

/-- Schur complement of a concave dual variable, including its optimizer. -/
theorem li_cell_dual (d b c : ℝ) (hd : d < 0) :
    IsGreatest (Set.range fun x : ℝ => d*x^2 + 2*b*x + c) (c - b^2/d) := by
  refine ⟨⟨-b/d,by field_simp; ring⟩,?_⟩
  rintro _ ⟨x,rfl⟩
  change d*x^2 + 2*b*x + c ≤ c - b^2/d
  rw [le_sub_comm,div_le_iff_of_neg hd]
  nlinarith only [sq_nonneg (d*x+b)]

/-- After subtracting the linear interpolant the remaining field vanishes at both
endpoints. The scalar U bounds the attractive part of the cell potential. -/
theorem li_cell_schur (w W B : ℝ → ℝ) (l r U : ℝ) (h : l < r)
    (hw : ContDiff ℝ 1 w) (hl : w l = 0) (hr : w r = 0)
    (hW : ∀ x ∈ Set.Icc l r, W x ≤ U)
    (hpos : 0 < 9 - 2 * (r-l)^2 * U)
    (hi : IntervalIntegrable (fun x => 2*B x*w x - W x*w x^2) volume l r)
    (hb : IntervalIntegrable (fun x => B x^2) volume l r) :
    let τ := 2*(r-l)^2/(9-2*(r-l)^2*U);
    -τ * (∫ x in l..r, B x^2) ≤ (∫ x in l..r, (deriv w x)^2)/2 +
      ∫ x in l..r, 2*B x*w x - W x*w x^2 := by
  intro τ
  let a := 9 / (2 * (r-l)^2)
  have hh : 0 < 2 * (r-l)^2 := by have := sub_pos.mpr h; positivity
  have he : (a-U)*τ = 1 := by
    have hr' := sub_pos.mpr h
    unfold a τ
    field_simp
  have ht : 0 < τ := div_pos hh hpos
  have iw := (hw.continuous.pow 2).intervalIntegrable l r (μ := volume)
  have hi' := intervalIntegral.integral_mono_on h.le (hb.const_mul (-τ))
    ((iw.const_mul a).add hi) (fun x hx => by
      change -τ * B x ^ 2 ≤ a * w x ^ 2 + (2*B x*w x - W x*w x^2)
      have hw' := mul_le_mul_of_nonneg_right (hW x hx) (sq_nonneg (w x))
      have key : 0 ≤ τ * B x ^ 2 + 2*B x*w x + (a-U)*w x^2 := by
        apply nonneg_of_mul_nonneg_left _ ht
        nlinarith only [sq_nonneg (τ*B x+w x),congrArg (· * w x ^ 2) he]
      linarith)
  rw [intervalIntegral.integral_add (iw.const_mul a) hi, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hi'
  simp only [Pi.pow_apply] at hi'
  refine hi'.trans (add_le_add ?_ le_rfl)
  unfold a
  rw [div_mul_eq_mul_div,div_le_div_iff₀ hh (by norm_num)]
  linarith only [li_cell_poincare w l r h hw hl hr]

end
end AtomicIonization.Unconditional
