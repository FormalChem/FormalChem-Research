module

public import FormalChemResearch.UniversalIonization.Spectral.RealHe7One

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter RealHamiltonian
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 1200000


open Set

/-- A regular Riccati multiplier on the closed cell. The argument of tan
stays in [-3/2, 3/2], so there are no singular endpoint terms. -/
theorem li_cell_poincare (w : ℝ → ℝ) (l r : ℝ) (h : l < r)
    (hw : ContDiff ℝ 1 w) (hl : w l = 0) (hr : w r = 0) :
    9 * (∫ x in l..r, (w x)^2) ≤ (r-l)^2 * (∫ x in l..r, (deriv w x)^2) := by
  let H := r-l
  have hH : 0 < H := sub_pos.mpr h
  let a (x : ℝ) := 3 * (x - (l+r)/2) / H
  let b (x : ℝ) := 3 * Real.tan (a x)
  have hc (x : ℝ) (hx : x ∈ uIcc l r) : Real.cos (a x) ≠ 0 := by
    rw [uIcc_of_le h.le] at hx
    have e : |a x| ≤ 3/2 := by
      rw [abs_le]
      unfold a
      constructor
      · rw [le_div_iff₀ hH]
        unfold H
        linarith [hx.1]
      rw [div_le_iff₀ hH]
      unfold H
      linarith [hx.2]
    exact (Real.cos_pos_of_mem_Ioo (abs_lt.mp
      (lt_of_le_of_lt e (by linarith [Real.pi_gt_three])))).ne'
  have db (x : ℝ) (hx : x ∈ uIcc l r) : HasDerivAt b ((9 + b x ^ 2) / H) x := by
    have ha : HasDerivAt a (3/H) x := by
      simpa only [mul_one] using (((hasDerivAt_id' x).sub_const ((l+r)/2)).const_mul 3).div_const H
    have hb := ((Real.hasDerivAt_tan (hc x hx)).comp x ha).const_mul 3
    change HasDerivAt b (3 * (1 / Real.cos (a x)^2 * (3/H))) x at hb
    rw [show (9 + b x ^ 2) / H = 3 * (1 / Real.cos (a x)^2 * (3/H)) by
      unfold b
      rw [Real.tan_eq_sin_div_cos]
      have hn := hc x hx
      field_simp
      nlinarith [Real.sin_sq_add_cos_sq (a x)]]
    exact hb
  let f x := H * b x * w x ^ 2
  let g x := (9+b x ^ 2) * w x ^ 2 + H * b x * (2 * w x * deriv w x)
  have hf (x) (hx : x ∈ uIcc l r) : HasDerivAt f (g x) x := by
    have dw := (hw.differentiable (by simp) x).hasDerivAt
    have he := ((db x hx).const_mul H).mul (dw.pow 2)
    simpa only [f,g,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_div_cancel₀ _ hH.ne',Pi.pow_apply] using! he
  have cb : ContinuousOn b (uIcc l r) := fun x hx => (db x hx).continuousAt.continuousWithinAt
  have cw := hw.continuous
  have cd : Continuous (deriv w) := hw.continuous_deriv le_rfl
  have ig : IntervalIntegrable g volume l r := by
    apply ContinuousOn.intervalIntegrable
    unfold g
    fun_prop
  have iw := (cw.pow 2).intervalIntegrable l r (μ := volume)
  have idw := (cd.pow 2).intervalIntegrable l r (μ := volume)
  have hi := intervalIntegral.integral_mono_on h.le
    ((iw.const_mul 9).sub (idw.const_mul (H^2))) ig (fun x _ => by
      change 9 * w x ^ 2 - H ^ 2 * deriv w x ^ 2 ≤ g x
      unfold g
      nlinarith only [sq_nonneg (H * deriv w x + b x * w x)])
  rw [intervalIntegral.integral_sub (iw.const_mul 9) (idw.const_mul (H^2)),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hf ig] at hi
  simpa only [f,H,Pi.pow_apply,hl,hr,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,sub_nonpos] using hi

end
end AtomicIonization.Unconditional
