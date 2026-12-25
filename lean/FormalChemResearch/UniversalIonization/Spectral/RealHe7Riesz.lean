module

public import FormalChemResearch.UniversalIonization.Spectral.RealRadialIntegrals

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open OAI.CoulombAtom MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate ContDiff Topology
noncomputable section
set_option maxHeartbeats 750000

def riesz (x y : Space) := ∫ z : Space, (‖x-z‖^2 * ‖y-z‖^2)⁻¹

namespace RieszIntegral

def env (r : ℝ) := (r^2 * (1+r^2))⁻¹

private theorem env_int (x : Space) : Integrable (fun z : Space => env ‖x-z‖) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_sub_left_eq_self (fun z : Space => env ‖z‖) volume x, integral_radial env]
  have h : (∫ r in Set.Ioi (0 : ℝ), env r * r^2) = Real.pi/2 := by
    have hh := integral_Ioi_inv_one_add_sq (i := 0)
    rw [Real.arctan_zero, sub_zero] at hh
    refine Eq.trans ?_ hh
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    unfold env
    field_simp
  rw [h]
  positivity

private theorem env_le {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (h : a ≤ b) (ht : d ≤ a+b) :
    (a^2*b^2)⁻¹ ≤ (1+4/d^2) * env a := by
  have h1 : a^2 ≤ b^2 := by gcongr
  have h2 : d^2 ≤ 4*b^2 := by nlinarith
  unfold env
  field_simp
  nlinarith only [h2,mul_le_mul_of_nonneg_left h1 (sq_nonneg d)]

theorem kernel_int {x y : Space} (h : x ≠ y) :
    Integrable (fun z : Space => (‖x-z‖^2 * ‖y-z‖^2)⁻¹) := by
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  let c := 1 + 4/‖x-y‖^2
  refine Integrable.mono_nonneg (((env_int x).const_mul c).add ((env_int y).const_mul c))
    (by fun_prop) (Eventually.of_forall fun z => by positivity) ?_
  filter_upwards [Measure.ae_ne (volume : Measure Space) x, Measure.ae_ne volume y] with z hx hy
  have ha := norm_pos_iff.mpr (sub_ne_zero.mpr hx.symm)
  have hb := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
  have ht := norm_sub_le_norm_sub_add_norm_sub x z y
  rw [norm_sub_rev z y] at ht
  rcases le_total ‖x-z‖ ‖y-z‖ with hl|hl
  · exact (env_le ha hb hd hl ht).trans (le_add_of_nonneg_right (by unfold env c; positivity : 0 ≤ c * env ‖y-z‖))
  · rw [mul_comm]
    exact (env_le hb ha hd hl (by rwa [add_comm])).trans
      (le_add_of_nonneg_left (by unfold env c; positivity : 0 ≤ c * env ‖x-z‖))

private theorem shift (x y : Space) : riesz x y = riesz (x-y) 0 := by
  unfold riesz
  rw [← integral_add_left_eq_self (fun z : Space => (‖x-z‖^2 * ‖y-z‖^2)⁻¹) y]
  simp only [← sub_sub, sub_self]

private theorem scale (x : Space) {r : ℝ} (hr : 0 < r) :
    riesz (r • x) 0 = riesz x 0 / r := by
  have hh := Measure.integral_comp_smul_of_nonneg volume
    (fun z : Space => (‖r • x-z‖^2 * ‖(0:Space)-z‖^2)⁻¹) r (hR := hr.le)
  have h (z : Space) : (‖r • x-r • z‖^2 * ‖(0:Space)-r • z‖^2)⁻¹ =
      (r^4)⁻¹ * (‖x-z‖^2 * ‖(0:Space)-z‖^2)⁻¹ := by
    rw [← smul_sub, zero_sub, norm_neg, zero_sub, norm_neg, norm_smul, norm_smul,
      Real.norm_of_nonneg hr.le, ← mul_inv]
    congr 1
    ring
  simp only [h, integral_const_mul, smul_eq_mul,
    show Module.finrank ℝ Space = 3 by simp [Space]] at hh
  change (r^4)⁻¹ * riesz x 0 = (r^3)⁻¹ * riesz (r • x) 0 at hh
  field_simp at hh ⊢
  linarith only [hh]

private theorem rotate {u v : Space} (h : ‖u‖ = ‖v‖) : riesz u 0 = riesz v 0 := by
  let e := (ℝ ∙ (u-v))ᗮ.reflection
  have he : e u = v := Submodule.reflection_sub h
  unfold riesz
  rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    (fun z : Space => (‖v-z‖^2 * ‖(0:Space)-z‖^2)⁻¹)]
  simp_rw [← he, ← map_sub, zero_sub, norm_neg, e.norm_map]

theorem kernel : ∃ c : ℝ, 0 < c ∧ ∀ x y : Space, x ≠ y → riesz x y = c / ‖x-y‖ := by
  let u : Space := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := by simp [u]
  refine ⟨riesz u 0, ?_, fun x y h => ?_⟩
  · have hi := kernel_int (show u ≠ 0 by intro he; simp [he] at hu)
    have hn : 0 ≤ riesz u 0 := integral_nonneg fun _ => by positivity
    refine hn.lt_of_ne fun h => ?_
    have hz := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall
      (fun z => by positivity)) hi).mp h.symm
    obtain ⟨z,hz',ha,hb⟩ := (hz.and ((Measure.ae_ne volume u).and (Measure.ae_ne volume 0))).exists
    have h1 := norm_pos_iff.mpr (sub_ne_zero.mpr ha.symm)
    have h2 := norm_pos_iff.mpr (sub_ne_zero.mpr hb.symm)
    exact (show 0 < (‖u-z‖^2 * ‖(0:Space)-z‖^2)⁻¹ by positivity).ne' hz'
  · rw [shift, ← scale u (norm_pos_iff.mpr (sub_ne_zero.mpr h))]
    exact rotate (by rw [norm_smul, hu, Real.norm_of_nonneg (norm_nonneg _), mul_one])

end RieszIntegral

theorem riesz_kernel : ∃ c : ℝ, 0 < c ∧ ∀ x y : Space, x ≠ y →
    Integrable (fun z : Space => (‖x-z‖^2 * ‖y-z‖^2)⁻¹) ∧ riesz x y = c / ‖x-y‖ := by
  obtain ⟨c,hc,h⟩ := RieszIntegral.kernel
  exact ⟨c,hc,fun x y hn => ⟨RieszIntegral.kernel_int hn,h x y hn⟩⟩

end
end AtomicIonization.Unconditional
