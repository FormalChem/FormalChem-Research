import Stage8Universal.Analytic.BochnerPositivity
import Stage8Universal.Analytic.KernelIntegral

noncomputable section
namespace Stage8Universal.Laguerre
open Real MeasureTheory Set PerdewSunSchurPSD
open scoped RealInnerProductSpace
set_option maxHeartbeats 1200000

private theorem polar (q : Space → ℝ) (hi : Integrable q) :
    ∫ x, q x = ∫ t in Ioi (0:ℝ), t^2 * sphereIntegral q t := by
  let σ := (volume : Measure Space).toSphere
  let τ := Measure.volumeIoiPow 2
  let A := ({(0:Space)}ᶜ : Set Space)
  have hA : MeasurableSet A := (measurableSet_singleton _).compl
  let e := homeomorphUnitSphereProd Space
  have he : MeasurePreserving e (volume.comap ((↑) : A → Space)) (σ.prod τ) := by
    simpa [σ, τ, Space] using (volume : Measure Space).measurePreserving_homeomorphUnitSphereProd
  have hq : Integrable (fun x : A => q x) (volume.comap ((↑) : A → Space)) :=
    (integrableOn_iff_comap_subtypeVal hA).1 hi.integrableOn
  let f (p : UnitSphere × Set.Ioi (0:ℝ)) := q (p.2.val • (p.1:Space))
  have hf : Integrable f (σ.prod τ) := (he.symm e.toMeasurableEquiv).integrable_comp_of_integrable hq
  have heq : ∫ x, q x = ∫ p, f p ∂σ.prod τ := by
    rw [show (∫ x, q x) = ∫ x : A, q x ∂volume.comap ((↑) : A → Space) by
      rw [integral_subtype_comap hA, show volume.restrict A = volume from restrict_compl_singleton 0]]
    exact ((he.symm e.toMeasurableEquiv).integral_comp e.symm.measurableEmbedding (fun x : A => q x)).symm
  rw [heq, integral_prod_symm f hf]
  change (∫ t : Set.Ioi (0:ℝ), sphereIntegral q t ∂τ) = _
  simp only [τ, Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul]
  · rw [integral_subtype_comap measurableSet_Ioi (fun r : ℝ => Real.toNNReal (r^2) • sphereIntegral q r)]
    simp [NNReal.smul_def, Real.toNNReal_of_nonneg (sq_nonneg _)]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

theorem polar_cos (A B : ℝ → ℝ) (w : Space)
    (hi : Integrable fun k : Space => A ‖k‖ * B ‖k‖ * cos ⟪w,k⟫) :
    (∫ k : Space, A ‖k‖ * B ‖k‖ * cos ⟪w,k⟫) =
      ∫ t in Ioi (0:ℝ), t^2 * (A t * B t * (4*π*sinc (t * ‖w‖))) := by
  rw [polar _ hi]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hn (u : UnitSphere) : ‖t • (u:Space)‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mem_sphere_zero_iff_norm.mp u.2, mul_one]
  have e := sinc_eq_sphere_avg t w 0
  rw [sub_zero, one_div, ← div_eq_inv_mul, eq_div_iff (by positivity)] at e
  simp only [sphereIntegral, hn, real_inner_comm _ w, integral_const_mul, ← e]
  ring

def Controlled (f : ℝ → ℝ) : Prop :=
  IntegrableOn f (Ioi 0) ∧ ∃ b : ℝ, ∀ t : ℝ, 0 ≤ t → ‖f t‖ ≤ b

private theorem controlled_moment (n : ℕ) : Controlled (fun t : ℝ => t^n * exp (-t)) := by
  refine ⟨moment_int n, n.factorial, fun t ht => ?_⟩
  dsimp only
  rw [Real.norm_of_nonneg (by positivity), Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (by positivity), mul_comm]
  exact (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos n : (0:ℝ) < n.factorial)).mp
    (Real.pow_div_factorial_le_exp t ht n)

private theorem Controlled.add {f g : ℝ → ℝ} (hf : Controlled f) (hg : Controlled g) :
    Controlled (fun t => f t + g t) := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,k⟩ := hg
  exact ⟨a.add c,b+d,fun t ht => (norm_add_le _ _).trans (add_le_add (h t ht) (k t ht))⟩

private theorem Controlled.mul {f : ℝ → ℝ} (hf : Controlled f) (c : ℝ) :
    Controlled (fun t => c * f t) := by
  obtain ⟨a,b,h⟩ := hf
  refine ⟨a.const_mul c, ‖c‖ * b, ?_⟩
  intro t ht
  dsimp only
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h t ht) (norm_nonneg _)

private theorem controlled_sum {s : Finset ℕ} {f : ℕ → ℝ → ℝ}
    (h : ∀ i, Controlled (f i)) : Controlled (fun t => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simp [Controlled]; exact ⟨0, fun _ _ => le_rfl⟩
  | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (h a).add ih

private theorem controlled_series (i : ℕ) (cs : List ℤ) :
    Controlled (fun t => t^2*exp (-t)*series i cs (2*t)) := by
  induction cs generalizing i with
  | nil => simp [series, Controlled]; exact ⟨0, fun _ _ => le_rfl⟩
  | cons c cs ih =>
    have e : (fun t => t^2*exp (-t)*series i (c::cs) (2*t)) = fun t =>
        (∑ j ∈ Finset.range (i+1), (c*coeff i j*2^j)*(t^(j+2)*exp (-t))) +
        t^2*exp (-t)*series (i+1) cs (2*t) := by
      funext t
      rw [series, mul_add]
      unfold L
      simp only [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by rw [pow_add, mul_pow]; ring
    rw [e]
    exact (controlled_sum (f := fun j t => (c*coeff i j*2^j)*(t^(j+2)*exp (-t)))
      (fun j => (controlled_moment _).mul _)).add (ih _)

def window (cs : List ℤ) (t : ℝ) := t * feature cs t

theorem controlled_window (cs : List ℤ) : Controlled (window cs) := by
  have e : window cs = fun t => (1/10^22)*(t^2*exp (-t)*series 0 cs (2*t)) := by
    funext t; unfold window feature; ring
  rw [e]
  exact (controlled_series 0 cs).mul _

theorem window_int (cs : List ℤ) :
    IntegrableOn (fun t => window cs t ^ 2) (Ioi 0) := by
  obtain ⟨hi,b,hb⟩ := controlled_window cs
  simp_rw [pow_two]
  exact hi.mul_bdd hi.aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hb t ht.le)

theorem window_continuous (cs : List ℤ) : Continuous (window cs) := by
  have hc (i : ℕ) : Continuous (series i cs) := by
    induction cs generalizing i with
    | nil => simp only [series]; fun_prop
    | cons c cs ih =>
      simp only [series, L]
      have := ih (i+1)
      fun_prop
  have := hc 0
  unfold window feature
  fun_prop

end Stage8Universal.Laguerre
