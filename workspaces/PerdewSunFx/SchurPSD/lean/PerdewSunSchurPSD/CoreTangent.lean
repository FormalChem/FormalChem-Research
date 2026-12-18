import PerdewSunSchurPSD.SchurPSDDuality

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory Set Filter
noncomputable section
namespace PerdewSunSchurPSD

def tangentPrice (R r : ℝ) : ℝ := (R-r)/R^2

theorem tangent_identity {R r s : ℝ} (hR : 0 < R) (h : 0 < r+s) :
    1/(r+s) - tangentPrice R r - tangentPrice R s = (r+s-R)^2/(R^2*(r+s)) ∧
    0 ≤ (r+s-R)^2/(R^2*(r+s)) := by
  constructor
  · unfold tangentPrice
    field_simp
    ring
  · positivity

theorem tangent_coulomb {R : ℝ} (hR : 0 < R) {x y : Space} (hxy : x ≠ y) :
    tangentPrice R ‖x‖ + tangentPrice R ‖y‖ ≤ 1/(‖x‖+‖y‖) ∧
    1/(‖x‖+‖y‖) ≤ 2 * coulombHalf x y := by
  have h := norm_sub_pos_iff.mpr hxy
  obtain ⟨he,hp⟩ := tangent_identity hR (h.trans_le (norm_sub_le x y))
  refine ⟨by linarith, (one_div_le_one_div_of_le h (norm_sub_le x y)).trans_eq ?_⟩
  unfold coulombHalf
  field_simp

def hartreePair (ρ : Space → ℝ) (z : PairSpace) := coulombHalf z.1 z.2 * ρ z.1 * ρ z.2

def corePrice (A : Set Space) (R : ℝ) := A.indicator (fun x => max 0 (tangentPrice R ‖x‖))

variable {N : ℕ} (γ : FiniteRankRDM N)

theorem admissible_bounded_real {g : Space → ℝ} (hg : Measurable g)
    {M : ℝ} (hb : ∀ x, |g x| ≤ M) : AdmissibleTest γ (fun x => g x) := by
  intro i j
  have hi : Integrable fun x => γ.φ i x * star (γ.φ j x) := by
    simpa [mul_comm] using γ.overlap_integrable j i
  simp_rw [mul_comm (_ * _) ((g _ : ℝ) : ℂ)]
  exact hi.bdd_mul (Complex.continuous_ofReal.measurable.comp hg).aestronglyMeasurable
    (.of_forall fun x => by simpa using hb x)

theorem exchange_energy_integrable {ρ : Space → ℝ} (hρ : density γ ≤ᵐ[volume] ρ)
    (hD : Integrable (hartreePair ρ)) :
    Integrable fun z : PairSpace => coulombHalf z.1 z.2 * exchangeHole γ z.1 z.2 := by
  have hk : Measurable (fun z : PairSpace => coulombHalf z.1 z.2) := by
    unfold coulombHalf
    fun_prop
  apply hD.mono' (hk.aestronglyMeasurable.mul (exchangeHole_integrable γ).aestronglyMeasurable)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hρ,
    Measure.quasiMeasurePreserving_snd.ae hρ] with z hx hy
  have hp : 0 ≤ coulombHalf z.1 z.2 := by unfold coulombHalf; positivity
  simp only [Pi.mul_apply]
  rw [Real.norm_of_nonneg (mul_nonneg hp (exchangeHole_nonneg γ _ _)), hartreePair, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((exchangeHole_le_density_mul γ _ _).trans
    (mul_le_mul hx hy (density_nonneg γ _) ((density_nonneg γ _).trans hx))) hp

theorem bounded_dual_integrable {ρ : Space → ℝ} (hρ : density γ ≤ᵐ[volume] ρ)
    (hD : Integrable (hartreePair ρ))
    {μ : Space → ℝ} (hm : Measurable μ) (hn : ∀ x, 0 ≤ μ x) {M : ℝ} (hb : ∀ x, μ x ≤ M)
    {F : Space → Space → ℝ} (hf : Measurable (Function.uncurry F))
    {B : ℝ} (hB : ∀ x y, |F x y| ≤ B) : DualIntegrable γ μ F := by
  have hμ (x) : ‖μ x‖ ≤ M := by rw [Real.norm_of_nonneg (hn x)]; exact hb x
  have hq := exchangeHole_integrable γ
  have hd := density_integrable γ
  refine ⟨exchange_energy_integrable γ hρ hD,
    hq.bdd_mul hf.aestronglyMeasurable (.of_forall fun z => hB _ _),
    hq.bdd_mul (hm.comp measurable_fst).aestronglyMeasurable (.of_forall fun z => hμ _),
    hd.bdd_mul hm.aestronglyMeasurable (.of_forall hμ), ?_⟩
  have hs : Measurable (fun z : PairSpace => dualSlack μ F z.1 z.2) := by
    change Measurable (fun z : PairSpace =>
      max 0 (1 / (2 * ‖z.1-z.2‖) + Function.uncurry F z - (μ z.1 + μ z.2)/2))
    fun_prop
  apply (hD.add ((hd.mul_prod hd).mul_const B)).mono'
    ((hd.mul_prod hd).aestronglyMeasurable.mul hs.aestronglyMeasurable)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hρ,
    Measure.quasiMeasurePreserving_snd.ae hρ] with z hx hy
  have hp : 0 ≤ coulombHalf z.1 z.2 := by unfold coulombHalf; positivity
  have hxy := mul_nonneg (density_nonneg γ z.1) (density_nonneg γ z.2)
  have he : dualSlack μ F z.1 z.2 ≤ coulombHalf z.1 z.2 + B :=
    max_le (add_nonneg hp ((abs_nonneg _).trans (hB z.1 z.2))) (by
      linarith [hn z.1, hn z.2, (le_abs_self _).trans (hB z.1 z.2)])
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg hxy (show 0 ≤ dualSlack μ F z.1 z.2 from le_max_left ..))]
  refine (mul_le_mul_of_nonneg_left he hxy).trans ?_
  simp only [hartreePair, mul_add]
  rw [mul_comm _ (coulombHalf _ _), mul_assoc (coulombHalf _ _) (ρ _)]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul hx hy (density_nonneg γ _) ((density_nonneg γ _).trans hx)) hp) _

theorem core_price_bounds {A : Set Space} (ha : MeasurableSet A) {R : ℝ} (hr : 0 < R) :
    Measurable (corePrice A R) ∧ (∀ x, 0 ≤ corePrice A R x) ∧
    (∀ x, corePrice A R x ≤ 1/R) := by
  refine ⟨Measurable.indicator (by unfold tangentPrice; fun_prop) ha,
    fun x => indicator_nonneg (fun _ _ => le_max_left ..) _, fun x => ?_⟩
  by_cases hx : x ∈ A
  · rw [corePrice, indicator_of_mem hx]
    apply max_le (by positivity)
    unfold tangentPrice
    field_simp
    linarith [norm_nonneg x]
  · rw [corePrice, indicator_of_notMem hx]
    positivity

theorem core_tangent_upper {ρ : Space → ℝ} (hρ : density γ ≤ᵐ[volume] ρ)
    (hi : Integrable ρ) (hD : Integrable (hartreePair ρ))
    {A : Set Space} (ha : MeasurableSet A) {R : ℝ} (hr : 0 < R)
    (hu : Integrable fun x => tangentPrice R ‖x‖ * A.indicator ρ x) :
    exchangeMagnitude γ ≤ (∫ z, hartreePair ρ z) -
      ((∫ x, A.indicator ρ x)-1) * (∫ x, tangentPrice R ‖x‖ * A.indicator ρ x) +
      ∫ x, max 0 (-tangentPrice R ‖x‖) * A.indicator ρ x := by
  let μ := corePrice A R
  let b := A.indicator ρ
  let u (x : Space) := tangentPrice R ‖x‖
  let T (z : PairSpace) := u z.1 * b z.1 * b z.2
  let Z := fun (_ _ : Space) => (0:ℝ)
  let E (z : PairSpace) := density γ z.1 * density γ z.2 * dualSlack μ Z z.1 z.2
  obtain ⟨hm,hn,hb⟩ := core_price_bounds ha hr
  have hd : DualIntegrable γ μ Z := bounded_dual_integrable γ hρ hD hm hn hb
    measurable_const (B := 0) (by simp [Z])
  have hdual := schur_psd_exchange_dual γ μ hn Z hd (by simp [Z])
  have hT : Integrable T := hu.mul_prod (hi.indicator ha)
  have hS : Integrable (fun z : PairSpace => T z.swap) := hT.swap
  have hne : ∀ᵐ z : PairSpace, z.1 ≠ z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
    exact .of_forall fun x => (volume.ae_ne x).mono fun y h => Ne.symm h
  have he : ∫ z, E z ≤ ∫ z, hartreePair ρ z - (T z + T z.swap)/2 := by
    apply integral_mono_ae hd.excess (hD.sub ((hT.add hS).div_const 2))
    filter_upwards [hne, Measure.quasiMeasurePreserving_fst.ae hρ,
      Measure.quasiMeasurePreserving_snd.ae hρ] with z hxy hx hy
    obtain ⟨x,y⟩ := z
    change density γ x ≤ ρ x at hx
    change density γ y ≤ ρ y at hy
    have hxx := (density_nonneg γ x).trans hx
    have hyy := (density_nonneg γ y).trans hy
    have hk : 0 ≤ coulombHalf x y := by unfold coulombHalf; positivity
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hx hy (density_nonneg γ y) hxx)
      (show 0 ≤ dualSlack μ Z x y from le_max_left ..)).trans ?_
    change ρ x * ρ y * max 0 (coulombHalf x y + 0 - (μ x + μ y)/2) ≤
      coulombHalf x y * ρ x * ρ y - (u x * b x * b y + u y * b y * b x)/2
    have outside : ρ x * ρ y * max 0 (coulombHalf x y + 0 - (μ x + μ y)/2) ≤
        coulombHalf x y * ρ x * ρ y := by
      rw [mul_assoc (coulombHalf _ _), mul_comm (coulombHalf _ _)]
      have hnx : 0 ≤ μ x := hn x
      have hny : 0 ≤ μ y := hn y
      exact mul_le_mul_of_nonneg_left (max_le hk (by linarith)) (mul_nonneg hxx hyy)
    by_cases hax : x ∈ A
    · by_cases hay : y ∈ A
      · have hc : u x + u y ≤ 2*coulombHalf x y :=
          (tangent_coulomb hr hxy).1.trans (tangent_coulomb hr hxy).2
        have hmx : u x ≤ μ x := by simp [μ,corePrice,hax,u]
        have hmy : u y ≤ μ y := by simp [μ,corePrice,hay,u]
        have hs : max 0 (coulombHalf x y + 0 - (μ x + μ y)/2) ≤
            coulombHalf x y - (u x+u y)/2 := max_le (by linarith) (by linarith)
        simp only [b, indicator_of_mem hax, indicator_of_mem hay]
        exact (mul_le_mul_of_nonneg_left hs (mul_nonneg hxx hyy)).trans_eq (by ring)
      · simpa [b,hay] using outside
    · simpa [b,hax] using outside
  have hμρ : Integrable (fun x => μ x * ρ x) := hi.bdd_mul hm.aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_of_nonneg (hn x)]; exact hb x)
  have hp := integral_mono_ae hd.densityCost hμρ
    (hρ.mono fun x h => mul_le_mul_of_nonneg_left h (hn x))
  have hneg : (fun x => max 0 (-u x) * b x) = fun x => μ x * ρ x - u x * b x := by
    funext x
    by_cases hx : x ∈ A
    · simp only [μ, corePrice, b, indicator_of_mem hx, u]
      rcases le_total 0 (tangentPrice R ‖x‖) with h | h
      · rw [max_eq_left (neg_nonpos.mpr h), max_eq_right h]; ring
      · rw [max_eq_right (neg_nonneg.mpr h), max_eq_left h]; ring
    · simp [μ,corePrice,hx,b]
  have ht : ∫ z, T z = (∫ x, u x * b x) * ∫ y, b y := integral_prod_mul (μ := volume) (ν := volume) (fun x => u x * b x) b
  have hTS : Integrable (fun z : PairSpace => T z + T z.swap) := hT.add hS
  rw [integral_sub hD (hTS.div_const 2), integral_div, integral_add hT hS,
    show (∫ z : PairSpace, T z.swap) = ∫ z, T z from integral_prod_swap T, ht] at he
  change exchangeMagnitude γ ≤ (∫ x, μ x * density γ x) + ∫ x, ∫ y, E (x,y) at hdual
  rw [← integral_prod E hd.excess] at hdual
  change exchangeMagnitude γ ≤ (∫ z, hartreePair ρ z) - ((∫ x, b x)-1) *
    (∫ x, u x * b x) + ∫ x, max 0 (-u x) * b x
  rw [hneg, integral_sub hμρ hu]
  change exchangeMagnitude γ ≤ (∫ x, μ x * density γ x) + ∫ z, E z at hdual
  unfold u b at he ⊢
  linarith only [hdual,hp,he]

end PerdewSunSchurPSD
