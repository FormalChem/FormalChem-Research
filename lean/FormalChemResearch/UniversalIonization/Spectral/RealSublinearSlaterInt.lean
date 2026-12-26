module

public import FormalChemResearch.UniversalIonization.Spectral.RealSlaterCondon

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional.Slater
open MeasureTheory OAI.CoulombAtom
noncomputable section
set_option maxHeartbeats 1200000

theorem hfDiagonal (u : Slater.Orbital) : Slater.direct u u - Slater.exchange u u = 0 :=
  sub_self _
theorem antisymmetric (a b c d r : ℝ) (hr : 0 ≤ r) :
    0 ≤ ((a*a)*(d*d)+(b*b)*(c*c)-2*(a*b)*(c*d))/(2*r) := by
  rw [show (a*a)*(d*d)+(b*b)*(c*c)-2*(a*b)*(c*d) = (a*d-b*c)^2 by ring]
  exact div_nonneg (sq_nonneg _) (by positivity)
theorem endpoint {a b C H Q : ℝ} (ha : a < 0) (hb : 0 < b) (hC : 0 ≤ C) :
    Q + H*a - C*a^2 ≤ Q ∨ Q + H*b - C*b^2 ≤ Q := by
  rcases le_total 0 H with h|h
  · left
    linarith only [mul_nonpos_of_nonneg_of_nonpos h ha.le, mul_nonneg hC (sq_nonneg a)]
  · right
    linarith only [mul_nonpos_of_nonpos_of_nonneg h hb.le, mul_nonneg hC (sq_nonneg b)]


def directIntegrand (u v : Orbital) (z : Space × Space) :=
  (u.f z.1 * u.f z.1) * (v.f z.2 * v.f z.2) / ‖z.1 - z.2‖

def exchangeIntegrand (u v : Orbital) (z : Space × Space) :=
  (u.f z.1 * v.f z.1) * (v.f z.2 * u.f z.2) / ‖z.1 - z.2‖

variable {u v : Orbital}

theorem direct_integrable (hu : Regular u) (hv : Regular v) :
    Integrable (directIntegrand u v) := by
  have h : ∀ i, Regular (![u,v] i) := by
    intro i
    fin_cases i
    · exact hu
    exact hv
  have hi := (product_regular ![u,v] h).pair_integrable 0 0 1 (by decide)
  apply ((volume_preserving_finTwoArrow Space).integrable_comp_emb
    MeasurableEquiv.finTwoArrow.measurableEmbedding).mp
  change Integrable (fun x : Configuration 2 =>
    (u.f (x 0) * u.f (x 0)) * (v.f (x 1) * v.f (x 1)) / ‖x 0 - x 1‖)
  simpa [productForm,Fin.prod_univ_two,Complex.norm_real,Real.norm_eq_abs,
    sq_abs, mul_pow, ← sq] using hi

theorem direct_comm (u v : Orbital) : direct u v = direct v u := by
  have h : directIntegrand v u ∘ Prod.swap = directIntegrand u v := by
    funext z
    simp only [Function.comp_apply, directIntegrand, Prod.fst_swap, Prod.snd_swap,
      norm_sub_rev z.2 z.1, mul_comm (v.f z.2 * v.f z.2)]
  change (∫ z, directIntegrand u v z) = ∫ z, directIntegrand v u z
  rw [← h]
  exact integral_prod_swap _

theorem exchange_integrable (hu : Regular u) (hv : Regular v) :
    Integrable (exchangeIntegrand u v) := by
  have hmeas {w : Orbital} (hw : Regular w) : AEStronglyMeasurable w.f volume := by
    simpa only [RCLike.re_to_complex,Complex.ofReal_re] using! hw.1.re.aestronglyMeasurable
  refine ((direct_integrable hu hv).add (direct_integrable hv hu)).mono' ?_ ?_
  · have h1 := (hmeas hu).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Space)))
    have h2 := (hmeas hu).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Space)))
    have h3 := (hmeas hv).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure Space)))
    have h4 := (hmeas hv).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Space)))
    unfold exchangeIntegrand
    simp only [div_eq_mul_inv]
    exact ((h1.mul h3).mul (h4.mul h2)).mul
      (show AEStronglyMeasurable (fun z : Space × Space => ‖z.1-z.2‖⁻¹) volume by fun_prop)
  refine ae_of_all _ fun z => ?_
  simp only [exchangeIntegrand, directIntegrand, Pi.add_apply, Real.norm_eq_abs, abs_div,
    abs_norm, ← add_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  apply abs_le.mpr
  constructor <;> nlinarith only [sq_nonneg (u.f z.1*v.f z.2 + v.f z.1*u.f z.2),
    sq_nonneg (u.f z.1*v.f z.2 - v.f z.1*u.f z.2),sq_nonneg (u.f z.1*v.f z.2),
    sq_nonneg (v.f z.1*u.f z.2)]

theorem pair_square (hu : Regular u) (hv : Regular v) :
    direct u v - exchange u v =
      (∫ z : Space × Space, (u.f z.1*v.f z.2 - v.f z.1*u.f z.2)^2 / ‖z.1-z.2‖) / 2 := by
  have he : (fun z : Space × Space => (u.f z.1*v.f z.2 - v.f z.1*u.f z.2)^2 / ‖z.1-z.2‖) =
      fun z => (directIntegrand u v z + directIntegrand v u z) - 2*exchangeIntegrand u v z := by
    funext z
    unfold directIntegrand exchangeIntegrand
    ring
  rw [he,integral_sub ((direct_integrable hu hv).fun_add (direct_integrable hv hu))
      ((exchange_integrable hu hv).const_mul 2),
    integral_add (direct_integrable hu hv) (direct_integrable hv hu),integral_const_mul]
  change _ = (direct u v + direct v u - 2 * exchange u v) / 2
  rw [direct_comm v u]
  ring

theorem pair_nonneg (hu : Regular u) (hv : Regular v) :
    0 ≤ direct u v - exchange u v := by
  rw [pair_square hu hv]
  exact div_nonneg (integral_nonneg fun _ => div_nonneg (sq_nonneg _) (norm_nonneg _))
    (by norm_num)

theorem interaction_nonneg {N : ℕ} {w : Fin N → Orbital} (hw : ∀ i, Regular (w i))
    (σ : Spins N) (i j : Fin N) : 0 ≤ interaction w σ i j := by
  unfold interaction
  split
  · exact pair_nonneg (hw i) (hw j)
  rw [sub_zero]
  exact integral_nonneg fun _ =>
    div_nonneg (mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (norm_nonneg _)

end
end AtomicIonization.Unconditional.Slater
