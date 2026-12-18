import PerdewSunSchurPSD.M1AllDensityMaster

/-!
# Countable spectral expansions and the finite-rank exchange bound

The density and its moment take values in ℝ≥0∞. Finiteness of the moment gives
absolute convergence of the kernel almost everywhere on the product space.
Only the squared modulus needs to be measurable, since orbital products are
unchanged by an arbitrary common pointwise phase.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Topology
open scoped ComplexConjugate ENNReal InnerProductSpace
noncomputable section

namespace Stage7C
open PerdewSunSchurPSD

structure CountableRankRDM where
  occ : ℕ → ℝ
  occ_bounds : ∀ i, 0 ≤ occ i ∧ occ i ≤ 1
  φ : ℕ → Space → ℂ
  overlap_integrable : ∀ i j, Integrable (fun x => conj (φ i x) * φ j x)
  orthonormal : ∀ i j, ∫ x, conj (φ i x) * φ j x = if i = j then 1 else 0

/-- Positive trace-class spectral data, with the trace given by the occupation sum. -/
structure TraceClassRDM extends CountableRankRDM where
  summable_occ : Summable occ

variable (γ : CountableRankRDM)

def truncate (N : ℕ) : FiniteRankRDM N where
  occ i := γ.occ i
  occ_bounds i := γ.occ_bounds i
  φ i := γ.φ i
  overlap_integrable i j := γ.overlap_integrable i j
  orthonormal i j := by simpa [Fin.ext_iff] using γ.orthonormal i j

def countableDensity (x : Space) : ℝ≥0∞ :=
  ∑' n, ENNReal.ofReal (γ.occ n * ‖γ.φ n x‖ ^ 2)

def countableDensityReal (x : Space) : ℝ := (countableDensity γ x).toReal

def countableGamma (x y : Space) : ℂ :=
  ∑' n, (γ.occ n : ℂ) * γ.φ n x * conj (γ.φ n y)

def countableExchangeHole (x y : Space) : ℝ≥0∞ :=
  ENNReal.ofReal (‖countableGamma γ x y‖ ^ 2)

def countableExtendedExchangeMagnitude : ℝ≥0∞ :=
  ∫⁻ z : PairSpace, ENNReal.ofReal (coulombHalf z.1 z.2) * countableExchangeHole γ z.1 z.2

def countableExtendedDensityMoment : ℝ≥0∞ :=
  ∫⁻ x, countableDensity γ x ^ (4 / 3 : ℝ)

def countableExchangeMagnitude : ℝ :=
  ∫ x, ∫ y, coulombHalf x y * ‖countableGamma γ x y‖ ^ 2

private theorem density_sum (N : ℕ) (x : Space) :
    ENNReal.ofReal (density (truncate γ N) x) =
      ∑ n ∈ Finset.range N, ENNReal.ofReal (γ.occ n * ‖γ.φ n x‖ ^ 2) := by
  rw [density, ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg ((truncate γ N).occ_bounds i).1 (sq_nonneg _))]
  exact Fin.sum_univ_eq_sum_range (fun n => ENNReal.ofReal (γ.occ n * ‖γ.φ n x‖ ^ 2)) N

theorem density_truncate_mono (x : Space) :
    Monotone (fun N => ENNReal.ofReal (density (truncate γ N) x)) := by
  simp_rw [density_sum]
  exact fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem tendsto_density_truncate (x : Space) :
    Tendsto (fun N => ENNReal.ofReal (density (truncate γ N) x)) atTop
      (𝓝 (countableDensity γ x)) := by
  simp_rw [density_sum]
  exact CompleteLattice.summable.hasSum.tendsto_sum_nat

theorem density_truncate_le (N : ℕ) (x : Space) :
    ENNReal.ofReal (density (truncate γ N) x) ≤ countableDensity γ x :=
  (density_truncate_mono γ x).ge_of_tendsto (tendsto_density_truncate γ x) N

theorem countableDensity_aemeasurable : AEMeasurable (countableDensity γ) := by
  exact (aestronglyMeasurable_of_tendsto_ae atTop
    (fun N => (density_integrable (truncate γ N)).aemeasurable.ennreal_ofReal.aestronglyMeasurable)
    (.of_forall (tendsto_density_truncate γ))).aemeasurable

theorem countableDensityReal_aemeasurable : AEMeasurable (countableDensityReal γ) :=
  (countableDensity_aemeasurable γ).ennreal_toReal

/-- Measurable representatives give a measurable kernel up to null sets. -/
theorem countableGamma_aemeasurable (hφ : ∀ i, AEMeasurable (γ.φ i)) :
    AEMeasurable (fun z : PairSpace => countableGamma γ z.1 z.2) := by
  unfold countableGamma
  exact AEMeasurable.tsum fun i => ((hφ i).comp_fst.const_mul _).mul
    (Complex.continuous_conj.measurable.comp_aemeasurable (hφ i).comp_snd)

/-- For the squared modulus the overlap hypotheses alone suffice. The two iterated
sums factor even for nonsummable series under the totalized `tsum` convention. -/
theorem countableExchangeHole_aemeasurable :
    AEMeasurable (fun z : PairSpace => countableExchangeHole γ z.1 z.2) := by
  let a (i : ℕ) (z : PairSpace) := (γ.occ i : ℂ) * γ.φ i z.1 * conj (γ.φ i z.2)
  have hm (i j) : AEMeasurable (fun z => a i z * conj (a j z)) := by
    have h₁ : AEMeasurable (fun z : PairSpace => conj (γ.φ j z.1) * γ.φ i z.1) :=
      (γ.overlap_integrable j i).aemeasurable.comp_fst
    have h₂ : AEMeasurable (fun z : PairSpace => conj (γ.φ i z.2) * γ.φ j z.2) :=
      (γ.overlap_integrable i j).aemeasurable.comp_snd
    refine ((h₁.mul h₂).const_mul ((γ.occ i : ℂ) * γ.occ j)).congr (.of_forall fun z => ?_)
    simp [a]
    ring
  have h : AEMeasurable (fun z => ∑' i, ∑' j, a i z * conj (a j z)) :=
    AEMeasurable.tsum fun i => AEMeasurable.tsum (hm i)
  refine h.re.ennreal_ofReal.congr (.of_forall fun z => ?_)
  dsimp only [countableExchangeHole, countableGamma, a]
  simp_rw [tsum_mul_left, tsum_mul_right, ← Complex.conj_tsum, Complex.mul_conj',
    ← Complex.ofReal_pow]
  rfl

theorem lintegral_countableDensity :
    ∫⁻ x, countableDensity γ x = ∑' n, ENNReal.ofReal (γ.occ n) := by
  have he (n : ℕ) (x : Space) : (conj (γ.φ n x) * γ.φ n x).re = ‖γ.φ n x‖ ^ 2 := by
    rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hi (n : ℕ) : Integrable (fun x => γ.occ n * ‖γ.φ n x‖ ^ 2) :=
    ((γ.overlap_integrable n n).re.congr (.of_forall (he n))).const_mul _
  unfold countableDensity
  rw [lintegral_tsum (fun n => (hi n).aemeasurable.ennreal_ofReal)]
  apply tsum_congr
  intro n
  rw [← ofReal_integral_eq_lintegral_ofReal (hi n)
    (.of_forall fun _ => mul_nonneg (γ.occ_bounds n).1 (sq_nonneg _)), integral_const_mul]
  simp_rw [← he n]
  rw [show (∫ x, (conj (γ.φ n x) * γ.φ n x).re) = _ from integral_re (γ.overlap_integrable n n)]
  simp [γ.orthonormal]

theorem TraceClassRDM.density_lt_top_ae (δ : TraceClassRDM) :
    ∀ᵐ x, countableDensity δ.toCountableRankRDM x < ⊤ := by
  apply ae_lt_top' (countableDensity_aemeasurable _)
  rw [lintegral_countableDensity]
  exact δ.summable_occ.tsum_ofReal_ne_top

theorem density_lt_top_ae_of_moment (h : countableExtendedDensityMoment γ ≠ ⊤) :
    ∀ᵐ x, countableDensity γ x < ⊤ := by
  filter_upwards [ae_lt_top' ((countableDensity_aemeasurable γ).pow_const (4 / 3 : ℝ)) h]
    with x hx
  exact lt_top_iff_ne_top.mpr fun e => hx.ne
    ((ENNReal.rpow_eq_top_iff_of_pos (by norm_num : (0 : ℝ) < 4 / 3)).mpr e)

private theorem moment_lintegral (h : ∀ᵐ x, countableDensity γ x < ⊤) :
    countableExtendedDensityMoment γ =
      ∫⁻ x, ENNReal.ofReal (countableDensityReal γ x ^ (4 / 3 : ℝ)) := by
  apply lintegral_congr_ae
  filter_upwards [h] with x hx
  rw [countableDensityReal, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg
    (by norm_num), ENNReal.ofReal_toReal hx.ne]

/-- Characterize the real moment domain without losing the infinite-density set
when converting to real numbers. -/
theorem countable_moment_ne_top_iff :
    countableExtendedDensityMoment γ ≠ ⊤ ↔ (∀ᵐ x, countableDensity γ x < ⊤) ∧
      Integrable fun x => countableDensityReal γ x ^ (4 / 3 : ℝ) := by
  have hi := lintegral_ofReal_ne_top_iff_integrable
    ((countableDensityReal_aemeasurable γ).pow_const (4 / 3 : ℝ)).aestronglyMeasurable
    (.of_forall fun _ => Real.rpow_nonneg ENNReal.toReal_nonneg _)
  constructor
  · intro h
    have hf := density_lt_top_ae_of_moment γ h
    exact ⟨hf, hi.mp ((moment_lintegral γ hf) ▸ h)⟩
  · rintro ⟨hf, h⟩
    rw [moment_lintegral γ hf]
    exact hi.mpr h

theorem extendedDensityMoment_truncate_le (N : ℕ) :
    extendedDensityMoment (truncate γ N) ≤ countableExtendedDensityMoment γ := by
  apply lintegral_mono
  intro x
  dsimp only
  rw [← ENNReal.ofReal_rpow_of_nonneg (density_nonneg _ _) (by norm_num : (0 : ℝ) ≤ 4 / 3)]
  exact ENNReal.rpow_le_rpow (density_truncate_le γ N x) (by norm_num)

/-- Finite Cauchy–Schwarz bounds the sum of the absolute values uniformly in the cutoff. -/
theorem summable_norm_countableGamma {x y : Space} (hx : countableDensity γ x < ⊤)
    (hy : countableDensity γ y < ⊤) :
    Summable fun n => ‖(γ.occ n : ℂ) * γ.φ n x * conj (γ.φ n y)‖ := by
  refine summable_of_sum_range_le (c := √(countableDensityReal γ x * countableDensityReal γ y))
    (fun _ => norm_nonneg _) fun N => Real.le_sqrt_of_sq_le ?_
  have hbound (z : Space) (hz : countableDensity γ z < ⊤) :
      density (truncate γ N) z ≤ countableDensityReal γ z := by
    simpa only [countableDensityReal, ENNReal.toReal_ofReal (density_nonneg _ _)] using
      ENNReal.toReal_mono hz.ne (density_truncate_le γ N z)
  refine le_trans ?_ (mul_le_mul (hbound x hx) (hbound y hy) (density_nonneg _ _)
    ENNReal.toReal_nonneg)
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun i _ => mul_nonneg (γ.occ_bounds i).1 (sq_nonneg _)
  · exact fun i _ => mul_nonneg (γ.occ_bounds i).1 (sq_nonneg _)
  · intro i _
    simp [truncate, Real.norm_eq_abs, abs_of_nonneg (γ.occ_bounds i).1]
    exact le_of_eq (by ring)

theorem tendsto_gamma_truncate {x y : Space} (hx : countableDensity γ x < ⊤)
    (hy : countableDensity γ y < ⊤) :
    Tendsto (fun N => gamma (truncate γ N) x y) atTop (𝓝 (countableGamma γ x y)) := by
  have h := (summable_norm_iff.mp (summable_norm_countableGamma γ hx hy)).hasSum.tendsto_sum_nat
  simp_rw [← Fin.sum_univ_eq_sum_range] at h
  exact h

theorem tendsto_gamma_truncate_ae (h : ∀ᵐ x, countableDensity γ x < ⊤) :
    ∀ᵐ z : PairSpace, Tendsto (fun N => gamma (truncate γ N) z.1 z.2) atTop
      (𝓝 (countableGamma γ z.1 z.2)) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h] with z hx hy
  exact tendsto_gamma_truncate γ hx hy

private def energy (z : PairSpace) : ℝ := coulombHalf z.1 z.2 * ‖countableGamma γ z.1 z.2‖ ^ 2

private def truncEnergy (N : ℕ) (z : PairSpace) : ℝ :=
  coulombHalf z.1 z.2 * exchangeHole (truncate γ N) z.1 z.2

private theorem truncEnergy_measurable (N : ℕ) : AEStronglyMeasurable (truncEnergy γ N) :=
  (measurable_const.div (measurable_const.mul (measurable_fst.sub measurable_snd).norm)
    ).aestronglyMeasurable.mul (exchangeHole_integrable (truncate γ N)).aestronglyMeasurable

private theorem tendsto_energy (h : ∀ᵐ x, countableDensity γ x < ⊤) :
    ∀ᵐ z, Tendsto (fun N => truncEnergy γ N z) atTop (𝓝 (energy γ z)) := by
  filter_upwards [tendsto_gamma_truncate_ae γ h] with z hz
  exact tendsto_const_nhds.mul (hz.norm.pow 2)

private theorem energy_lintegral :
    countableExtendedExchangeMagnitude γ = ∫⁻ z, ENNReal.ofReal (energy γ z) := by
  unfold countableExtendedExchangeMagnitude countableExchangeHole energy
  apply lintegral_congr
  intro z
  exact (ENNReal.ofReal_mul (by unfold coulombHalf; positivity)).symm

/-- Fatou's lemma applies to the energies even though the kernels can interfere. -/
theorem countableExtendedExchangeMagnitude_le_liminf (h : ∀ᵐ x, countableDensity γ x < ⊤) :
    countableExtendedExchangeMagnitude γ ≤
      liminf (fun N => extendedExchangeMagnitude (truncate γ N)) atTop := by
  rw [energy_lintegral]
  refine le_trans ?_ (lintegral_liminf_le' (u := atTop)
    (fun N => (truncEnergy_measurable γ N).aemeasurable.ennreal_ofReal))
  apply lintegral_mono_ae
  filter_upwards [tendsto_energy γ h] with z hz
  exact (ENNReal.tendsto_ofReal hz).liminf_eq.ge

variable {c : ℝ} (hc : 0 < c)
  (hfin : ∀ {N : ℕ} (δ : FiniteRankRDM N),
    extendedExchangeMagnitude δ ≤ ENNReal.ofReal c * extendedDensityMoment δ)
  (γ : CountableRankRDM)

include hc hfin in
/-- Transfer a positive finite-rank coefficient without a trace or moment assumption. -/
theorem countable_extended_exchange_of_finiteRank :
    countableExtendedExchangeMagnitude γ ≤ ENNReal.ofReal c * countableExtendedDensityMoment γ := by
  by_cases h : countableExtendedDensityMoment γ = ⊤
  · simp [h, (ENNReal.ofReal_pos.mpr hc).ne']
  refine (countableExtendedExchangeMagnitude_le_liminf γ
    (density_lt_top_ae_of_moment γ h)).trans ?_
  exact liminf_le_of_frequently_le' (Eventually.frequently (.of_forall fun N =>
    (hfin (truncate γ N)).trans (mul_le_mul_right (extendedDensityMoment_truncate_le γ N) _)))

private theorem spin_factor :
    (2 : ℝ) ^ (4 / 3 : ℝ) = 2 * 2 ^ (1 / 3 : ℝ) := by
  rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_one]

include hc hfin in
theorem countable_extended_unpolarized_of_finiteRank :
    2 * countableExtendedExchangeMagnitude γ ≤ ENNReal.ofReal (c / 2 ^ (1 / 3 : ℝ)) *
      ∫⁻ x, (2 * countableDensity γ x) ^ (4 / 3 : ℝ) := by
  have ht : (2 : ℝ≥0∞) ^ (4 / 3 : ℝ) = ENNReal.ofReal (2 * 2 ^ (1 / 3 : ℝ)) := by
    rw [← spin_factor, ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num),
      ENNReal.ofReal_ofNat]
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4 / 3), ht]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (div_nonneg hc.le (by positivity)),
    show c / 2 ^ (1 / 3 : ℝ) * (2 * 2 ^ (1 / 3 : ℝ)) = 2 * c by field_simp,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_assoc]
  exact mul_le_mul_right (countable_extended_exchange_of_finiteRank hc hfin γ) _

variable (hγ : ∀ᵐ x, countableDensity γ x < ⊤)
  (hρ : Integrable fun x => countableDensityReal γ x ^ (4 / 3 : ℝ))

include hγ hρ in
private theorem moment_eq_ofReal :
    countableExtendedDensityMoment γ =
      ENNReal.ofReal (∫ x, countableDensityReal γ x ^ (4 / 3 : ℝ)) := by
  rw [ofReal_integral_eq_lintegral_ofReal hρ (.of_forall fun _ =>
    Real.rpow_nonneg ENNReal.toReal_nonneg _)]
  exact moment_lintegral γ hγ

include hc hfin hγ hρ in
theorem countable_exchange_integrable_of_finiteRank :
    Integrable fun z : PairSpace => coulombHalf z.1 z.2 * ‖countableGamma γ z.1 z.2‖ ^ 2 := by
  have h := countable_extended_exchange_of_finiteRank hc hfin γ
  rw [energy_lintegral, moment_eq_ofReal γ hγ hρ] at h
  have hm : AEStronglyMeasurable (energy γ) := aestronglyMeasurable_of_tendsto_ae atTop
    (truncEnergy_measurable γ) (tendsto_energy γ hγ)
  exact (lintegral_ofReal_ne_top_iff_integrable hm (.of_forall fun z =>
    mul_nonneg (by unfold coulombHalf; positivity) (sq_nonneg _))).mp
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) h)

include hc hfin hγ hρ in
/-- The a.e. finiteness hypothesis matters since `ENNReal.toReal ⊤ = 0`.
For trace-class data it follows from the occupation sum. -/
theorem countable_exchange_of_finiteRank :
    countableExchangeMagnitude γ ≤ c * ∫ x, countableDensityReal γ x ^ (4 / 3 : ℝ) := by
  have h := countable_extended_exchange_of_finiteRank hc hfin γ
  have hi := countable_exchange_integrable_of_finiteRank hc hfin γ hγ hρ
  rw [energy_lintegral, moment_eq_ofReal γ hγ hρ, ← ENNReal.ofReal_mul hc.le] at h
  unfold energy at h
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun z =>
      mul_nonneg (by unfold coulombHalf; positivity) (sq_nonneg _)),
    show (∫ z : PairSpace, coulombHalf z.1 z.2 * ‖countableGamma γ z.1 z.2‖ ^ 2) = _ from
      integral_prod _ hi] at h
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.le (integral_nonneg fun _ =>
    Real.rpow_nonneg ENNReal.toReal_nonneg _))).mp h

include hc hfin hγ hρ in
theorem countable_unpolarized_of_finiteRank :
    2 * countableExchangeMagnitude γ ≤ c / 2 ^ (1 / 3 : ℝ) *
      ∫ x, (2 * countableDensityReal γ x) ^ (4 / 3 : ℝ) := by
  have hd (x : Space) : 0 ≤ countableDensityReal γ x := ENNReal.toReal_nonneg
  simp_rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (hd _), spin_factor, integral_const_mul]
  rw [← mul_assoc, show c / 2 ^ (1 / 3 : ℝ) * (2 * 2 ^ (1 / 3 : ℝ)) = 2 * c by field_simp,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (countable_exchange_of_finiteRank hc hfin γ hγ hρ) (by norm_num)

variable (δ : TraceClassRDM)
  (hδ : Integrable fun x => countableDensityReal δ.toCountableRankRDM x ^ (4 / 3 : ℝ))

include hc hfin hδ in
theorem traceClass_exchange_of_finiteRank :
    countableExchangeMagnitude δ.toCountableRankRDM ≤
      c * ∫ x, countableDensityReal δ.toCountableRankRDM x ^ (4 / 3 : ℝ) :=
  countable_exchange_of_finiteRank hc hfin _ δ.density_lt_top_ae hδ

include hc hfin hδ in
theorem traceClass_unpolarized_of_finiteRank :
    2 * countableExchangeMagnitude δ.toCountableRankRDM ≤ c / 2 ^ (1 / 3 : ℝ) *
      ∫ x, (2 * countableDensityReal δ.toCountableRankRDM x) ^ (4 / 3 : ℝ) :=
  countable_unpolarized_of_finiteRank hc hfin _ δ.density_lt_top_ae hδ

abbrev OrbitalL2 := Lp ℂ 2 (volume : Measure Space)

/-- Disjoint balls supply infinitely many independent indicator functions. -/
private theorem basis_infinite {ι : Type} (b : HilbertBasis ι ℂ OrbitalL2) : Infinite ι := by
  choose a ha using fun n : ℕ => exists_norm_eq Space (show 0 ≤ (n : ℝ) by positivity)
  let B (n : ℕ) := Metric.ball (a n) (1 / 2)
  have hm (n) : MeasurableSet (B n) := measurableSet_ball
  have hf (n) : volume (B n) ≠ ⊤ := measure_ball_lt_top.ne
  let v (n : ℕ) : OrbitalL2 := indicatorConstLp 2 (hm n) (hf n) 1
  have he (i j) : ⟪v i, v j⟫_ℂ = (volume.real (B i ∩ B j) : ℂ) :=
    L2.inner_indicatorConstLp_one_indicatorConstLp_one (hm i) (hm j) (hf i) (hf j)
  have hv : LinearIndependent ℂ v := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i hi
      have hp : 0 < volume.real (B i) := ENNReal.toReal_pos
        (Metric.measure_ball_pos volume (a i) (by norm_num : (0 : ℝ) < 1 / 2)).ne' (hf i)
      have h := he i i
      simp [hi] at h
      exact hp.ne' (Complex.ofReal_eq_zero.mp h.symm)
    · intro i j hij
      have hd : Disjoint (B i) (B j) := by
        apply Metric.ball_disjoint_ball
        rw [dist_eq_norm]
        refine le_trans ?_ (abs_norm_sub_norm_le _ _)
        rw [ha, ha, le_abs]
        rcases lt_or_gt_of_ne hij with h | h
        · right
          linarith [show (i : ℝ) + 1 ≤ j by exact_mod_cast h]
        · left
          linarith [show (j : ℝ) + 1 ≤ i by exact_mod_cast h]
      rw [he, Set.disjoint_iff_inter_eq_empty.mp hd]
      simp
  refine ⟨fun h => ?_⟩
  let := Fintype.ofFinite ι
  let := Module.Finite.of_basis b.toOrthonormalBasis.toBasis
  exact Infinite.not_finite hv.finite

private theorem extend_orthonormal {N : ℕ} {v : Fin N → OrbitalL2} (hv : Orthonormal ℂ v) :
    ∃ w : ℕ → OrbitalL2, Orthonormal ℂ w ∧ ∀ i : Fin N, w i = v i := by
  obtain ⟨s, b, hs, hb⟩ := hv.toSubtypeRange.exists_hilbertBasis_extension
  have hinf := (Set.infinite_coe_iff.mp (basis_infinite b)).sdiff (Set.finite_range v)
  let e := hinf.natEmbedding _
  let f (n : ℕ) : s := if h : n < N then ⟨v ⟨n, h⟩, hs (Set.mem_range_self _)⟩
    else ⟨(e n).val, (e n).property.1⟩
  have inj : Function.Injective f := by
    intro i j hij
    have h := congrArg Subtype.val hij
    dsimp only [f] at h
    split_ifs at h with hi hj hj
    · exact congrArg Fin.val (hv.linearIndependent.injective h)
    · exact ((e j).property.2 ⟨⟨i, hi⟩, h⟩).elim
    · exact ((e i).property.2 ⟨⟨j, hj⟩, h.symm⟩).elim
    · exact e.injective (Subtype.ext h)
  refine ⟨b ∘ f, b.orthonormal.comp f inj, fun i => ?_⟩
  simp [hb, f, i.isLt]

private theorem phase_cancel {u : ℂ} (hu : ‖u‖ = 1) (a b : ℂ) :
    conj (u * a) * (u * b) = conj a * b := by
  rw [map_mul, show conj u * conj a * (u * b) = (u * conj u) * (conj a * b) by ring,
    Complex.mul_conj', hu]
  simp

variable {N : ℕ} (δ : FiniteRankRDM N)

/-- Normalize the phase of the last nonzero orbital seen so far. The input assumptions
give measurability of overlaps even when individual representatives are nonmeasurable. -/
private theorem measurable_phase (s : Finset (Fin N)) :
    ∃ u : Space → ℂ, (∀ x, ‖u x‖ = 1) ∧
      ∀ i ∈ s, AEMeasurable (fun x => u x * δ.φ i x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => norm_one, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨u, hu, hmeas⟩ := ih
    let Z := {x | δ.φ i x = 0}
    have hn : AEMeasurable (fun x => ‖δ.φ i x‖) := by
      refine (δ.overlap_integrable i i).aemeasurable.norm.sqrt.congr (.of_forall fun x => ?_)
      simp [← sq, Real.sqrt_sq (norm_nonneg _)]
    have hz : NullMeasurableSet Z volume := by
      simpa [Z] using nullMeasurableSet_eq_fun hn (aemeasurable_const (b := 0))
    let w (x : Space) := if δ.φ i x = 0 then u x else conj (δ.φ i x) / (‖δ.φ i x‖ : ℂ)
    refine ⟨w, fun x => ?_, ?_⟩
    · by_cases h : δ.φ i x = 0
      · simp [w, h, hu]
      · simp [w, h]
    · intro j hj
      have h := (δ.overlap_integrable i j).aemeasurable.div hn.complex_ofReal
      rcases Finset.mem_insert.mp hj with rfl | hj
      · refine h.congr (.of_forall fun x => ?_)
        by_cases hx : δ.φ j x = 0 <;> simp [w, hx, div_mul_eq_mul_div]
      · refine (h.add ((hmeas j hj).indicator₀ hz)).congr (.of_forall fun x => ?_)
        by_cases hx : δ.φ i x = 0 <;> simp [w, Z, hx, Set.indicator, div_mul_eq_mul_div]

private theorem exists_extension :
    ∃ Γ : CountableRankRDM, truncate Γ N = δ ∧ ∀ n ≥ N, Γ.occ n = 0 := by
  obtain ⟨u, hu, hm⟩ := measurable_phase δ Finset.univ
  let ψ (i : Fin N) (x : Space) := u x * δ.φ i x
  have hψ (i) : MemLp (ψ i) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm (hm i (Finset.mem_univ _)).aestronglyMeasurable).mpr
    refine (δ.overlap_integrable i i).re.congr (.of_forall fun x => ?_)
    change (conj (δ.φ i x) * δ.φ i x).re = ‖u x * δ.φ i x‖ ^ 2
    rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
      norm_mul, hu, one_mul]
  let v (i : Fin N) := (hψ i).toLp (ψ i)
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [L2.inner_def, ← δ.orthonormal i j]
    apply integral_congr_ae
    filter_upwards [(hψ i).coeFn_toLp, (hψ j).coeFn_toLp] with x hi hj
    rw [RCLike.inner_apply, mul_comm]
    exact (congrArg₂ (fun a b : ℂ => conj a * b) hi hj).trans (phase_cancel (hu x) _ _)
  obtain ⟨w, hw, hwv⟩ := extend_orthonormal hv
  let φ (n : ℕ) (x : Space) := if h : n < N then δ.φ ⟨n, h⟩ x else conj (u x) * w n x
  have hφ (n) : ∀ᵐ x, w n x = u x * φ n x := by
    by_cases hn : n < N
    · rw [hwv ⟨n, hn⟩]
      simp only [φ, dite_eq_left hn]
      exact (hψ ⟨n, hn⟩).coeFn_toLp
    · exact .of_forall fun x => by simp [φ, hn, ← mul_assoc, Complex.mul_conj', hu]
  have he (i j) : (fun x => ⟪w i x, w j x⟫_ℂ) =ᵐ[volume] fun x => conj (φ i x) * φ j x := by
    filter_upwards [hφ i, hφ j] with x hi hj
    rw [RCLike.inner_apply, mul_comm, hi, hj, phase_cancel (hu x)]
  let Γ : CountableRankRDM := {
    occ := fun n => if h : n < N then δ.occ ⟨n, h⟩ else 0
    occ_bounds := fun n => by
      split
      · exact δ.occ_bounds _
      · simp
    φ := φ
    overlap_integrable := fun i j => (L2.integrable_inner (𝕜 := ℂ) (w i) (w j)).congr (he i j)
    orthonormal := fun i j => by
      rw [← integral_congr_ae (he i j), ← L2.inner_def, orthonormal_iff_ite.mp hw] }
  refine ⟨Γ, ?_, fun n hn => dite_eq_right (not_lt.mpr hn)⟩
  have ho : (truncate Γ N).occ = δ.occ := by funext i; simp [truncate, Γ]
  have hp : (truncate Γ N).φ = δ.φ := by funext i x; simp [truncate, Γ, φ]
  exact (FiniteRankRDM.mk.injEq ..).mpr ⟨ho, hp⟩

/-- Keep the given representatives exactly, extending the family by unoccupied orbitals. -/
def _root_.PerdewSunSchurPSD.FiniteRankRDM.toCountableRankRDM : CountableRankRDM :=
  (exists_extension δ).choose

theorem _root_.PerdewSunSchurPSD.FiniteRankRDM.truncate_toCountableRankRDM :
    truncate δ.toCountableRankRDM N = δ :=
  (exists_extension δ).choose_spec.1

theorem _root_.PerdewSunSchurPSD.FiniteRankRDM.toCountableRankRDM_injective :
    Function.Injective (_root_.PerdewSunSchurPSD.FiniteRankRDM.toCountableRankRDM (N := N)) :=
  Function.LeftInverse.injective (g := fun Γ => truncate Γ N)
    _root_.PerdewSunSchurPSD.FiniteRankRDM.truncate_toCountableRankRDM

theorem _root_.PerdewSunSchurPSD.FiniteRankRDM.toCountableRankRDM_occ_eq_zero (n : ℕ) (hn : N ≤ n) :
    δ.toCountableRankRDM.occ n = 0 :=
  (exists_extension δ).choose_spec.2 n hn

theorem _root_.PerdewSunSchurPSD.FiniteRankRDM.summable_occ_toCountableRankRDM :
    Summable δ.toCountableRankRDM.occ :=
  summable_of_ne_finset_zero (s := Finset.range N) fun n hn =>
    δ.toCountableRankRDM_occ_eq_zero n (not_lt.mp (mt Finset.mem_range.mpr hn))

theorem _root_.PerdewSunSchurPSD.FiniteRankRDM.countableDensity_eq (x : Space) :
    countableDensity δ.toCountableRankRDM x = ENNReal.ofReal (density δ x) := by
  have ht := density_sum δ.toCountableRankRDM N x
  rw [δ.truncate_toCountableRankRDM] at ht
  rw [ht, countableDensity]
  apply tsum_eq_sum
  intro n hn
  simp [δ.toCountableRankRDM_occ_eq_zero n (not_lt.mp (mt Finset.mem_range.mpr hn))]

theorem _root_.PerdewSunSchurPSD.FiniteRankRDM.countableDensityReal_eq (x : Space) :
    countableDensityReal δ.toCountableRankRDM x = density δ x := by
  rw [countableDensityReal, δ.countableDensity_eq, ENNReal.toReal_ofReal (density_nonneg _ _)]

theorem _root_.PerdewSunSchurPSD.FiniteRankRDM.countableGamma_eq (x y : Space) :
    countableGamma δ.toCountableRankRDM x y = gamma δ x y := by
  unfold countableGamma
  rw [tsum_eq_sum (s := Finset.range N), ← Fin.sum_univ_eq_sum_range]
  · change gamma (truncate δ.toCountableRankRDM N) x y = gamma δ x y
    rw [δ.truncate_toCountableRankRDM]
  · intro n hn
    simp [δ.toCountableRankRDM_occ_eq_zero n (not_lt.mp (mt Finset.mem_range.mpr hn))]

theorem _root_.PerdewSunSchurPSD.FiniteRankRDM.countableExchangeHole_eq (x y : Space) :
    countableExchangeHole δ.toCountableRankRDM x y = ENNReal.ofReal (exchangeHole δ x y) := by
  rw [countableExchangeHole, δ.countableGamma_eq, exchangeHole]

theorem _root_.PerdewSunSchurPSD.FiniteRankRDM.countableExtendedDensityMoment_eq :
    countableExtendedDensityMoment δ.toCountableRankRDM = extendedDensityMoment δ := by
  simp only [countableExtendedDensityMoment, extendedDensityMoment, δ.countableDensity_eq,
    ENNReal.ofReal_rpow_of_nonneg (density_nonneg _ _) (by norm_num : (0 : ℝ) ≤ 4 / 3)]

theorem _root_.PerdewSunSchurPSD.FiniteRankRDM.countableExtendedExchangeMagnitude_eq :
    countableExtendedExchangeMagnitude δ.toCountableRankRDM = extendedExchangeMagnitude δ := by
  simp only [energy_lintegral, energy, δ.countableGamma_eq, extendedExchangeMagnitude, exchangeHole]

theorem _root_.PerdewSunSchurPSD.FiniteRankRDM.countableExchangeMagnitude_eq :
    countableExchangeMagnitude δ.toCountableRankRDM = exchangeMagnitude δ := by
  simp only [countableExchangeMagnitude, δ.countableGamma_eq, exchangeMagnitude, exchangeHole]

open Module.End
open scoped InnerProduct

private theorem orthonormal_countable {ι : Type} {v : ι → OrbitalL2}
    (hv : Orthonormal ℂ v) : Countable ι := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (v i) (1 / 2))
    ?_ (fun _ => Metric.isOpen_ball) (fun _ => Metric.nonempty_ball.mpr (by norm_num))
  intro i j hij
  apply Metric.ball_disjoint_ball
  rw [dist_eq_norm]
  have h := norm_sub_sq (𝕜 := ℂ) (v i) (v j)
  rw [hv.inner_eq_zero hij, hv.norm_eq_one, hv.norm_eq_one, map_zero] at h
  nlinarith [norm_nonneg (v i - v j)]

/-- Assemble bases of the closed eigenspaces, including the kernel. -/
private theorem compact_eigenbasis {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) (hk : IsCompactOperator T) (hs : T.IsSymmetric) :
    ∃ (ι : Type) (b : HilbertBasis ι ℂ E), ∀ i, ∃ μ : ℂ, T (b i) = μ • b i := by
  let S (μ : ℂ) := eigenspace T.toLinearMap μ
  have hcomplete (μ : ℂ) : CompleteSpace (S μ) := by
    have hclosed : IsClosed (S μ : Set E) := by
      have he : (S μ : Set E) = {x | T x = μ • x} := by
        ext x
        exact mem_eigenspace_iff
      rw [he]
      exact isClosed_eq T.continuous (continuous_const.smul continuous_id)
    exact hclosed.isComplete.completeSpace_coe
  choose ι b _ using fun μ => exists_hilbertBasis ℂ (S μ)
  let I := Σ μ, ι μ
  let v (i : I) : E := b i.1 i.2
  have hv : Orthonormal ℂ v :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      (fun μ => (b μ).orthonormal)
  let K := Submodule.span ℂ (Set.range v)
  have hd : (⨆ μ, S μ) ≤ K.topologicalClosure := by
    refine iSup_le fun μ x hx => ?_
    have h := (S μ).subtypeL.hasSum ((b μ).hasSum_repr ⟨x, hx⟩)
    refine K.isClosed_topologicalClosure.mem_of_tendsto h (.of_forall fun s =>
      K.le_topologicalClosure (K.sum_mem fun i _ => ?_))
    rw [map_smul]
    exact K.smul_mem _ (Submodule.subset_span ⟨⟨μ, i⟩, rfl⟩)
  have hsp : ⊤ ≤ K.topologicalClosure := by
    have h := Submodule.topologicalClosure_minimal _ hd K.isClosed_topologicalClosure
    have hbot : (⨆ μ, S μ)ᗮ = ⊥ :=
      ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hk hs
    rwa [← Submodule.orthogonal_orthogonal_eq_closure, hbot, Submodule.bot_orthogonal_eq_top] at h
  refine ⟨I, HilbertBasis.mk hv hsp, fun i => ⟨i.1, ?_⟩⟩
  rw [HilbertBasis.coe_mk]
  exact mem_eigenspace_iff.mp (b i.1 i.2).property

private theorem compact_nat_eigenbasis (T : OrbitalL2 →L[ℂ] OrbitalL2)
    (hk : IsCompactOperator T) (hs : T.IsSymmetric) :
    ∃ b : HilbertBasis ℕ ℂ OrbitalL2, ∀ i, ∃ μ : ℂ, T (b i) = μ • b i := by
  obtain ⟨ι, b, hb⟩ := compact_eigenbasis T hk hs
  have := basis_infinite b
  have := orthonormal_countable b.orthonormal
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := ι)
  have hd : ⊤ ≤ (Submodule.span ℂ (Set.range (b ∘ e))).topologicalClosure := by
    rw [e.surjective.range_comp]
    exact b.dense_span.ge
  refine ⟨HilbertBasis.mk (b.orthonormal.comp e e.injective) hd, fun i => ?_⟩
  rw [HilbertBasis.coe_mk]
  exact hb (e i)

/-- A spectral representation records the representatives and the operator on the full basis. -/
def SpectralRepresentation (T : OrbitalL2 →L[ℂ] OrbitalL2) (γ : CountableRankRDM)
    (b : HilbertBasis ℕ ℂ OrbitalL2) : Prop :=
  (∀ n, γ.φ n = ⇑(b n)) ∧ ∀ n, T (b n) = (γ.occ n : ℂ) • b n

theorem SpectralRepresentation.hasSum {T : OrbitalL2 →L[ℂ] OrbitalL2}
    {γ : CountableRankRDM} {b : HilbertBasis ℕ ℂ OrbitalL2}
    (h : SpectralRepresentation T γ b) (f : OrbitalL2) :
    HasSum (fun n => ((γ.occ n : ℂ) * ⟪b n, f⟫_ℂ) • b n) (T f) := by
  simpa only [map_smul, h.2, HilbertBasis.repr_apply_apply, smul_smul, mul_comm]
    using T.hasSum (b.hasSum_repr f)

/-- The operator inequalities use the Loewner order. Positivity supplies self-adjointness. -/
theorem exists_countableRankRDM_of_compact (T : OrbitalL2 →L[ℂ] OrbitalL2)
    (hk : IsCompactOperator T) (h0 : 0 ≤ T) (h1 : T ≤ 1) :
    ∃ (γ : CountableRankRDM) (b : HilbertBasis ℕ ℂ OrbitalL2), SpectralRepresentation T γ b := by
  have hp := ContinuousLinearMap.nonneg_iff_isPositive.mp h0
  obtain ⟨b, hb⟩ := compact_nat_eigenbasis T hk hp.isSymmetric
  choose μ hμ using hb
  have hi (n) : ⟪b n, T (b n)⟫_ℂ = μ n := by
    rw [hμ, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
    simp
  have hreal (n) : ((μ n).re : ℂ) = μ n := by
    apply Complex.conj_eq_iff_re.mp
    apply hp.isSymmetric.conj_eigenvalue_eq_self
    exact hasEigenvalue_of_hasEigenvector
      ⟨mem_eigenspace_iff.mpr (hμ n), b.orthonormal.ne_zero n⟩
  have hbounds (n) : 0 ≤ (μ n).re ∧ (μ n).re ≤ 1 := by
    have hn := hp.re_inner_nonneg_right (b n)
    have hu := (ContinuousLinearMap.le_def.mp h1).re_inner_nonneg_right (b n)
    rw [hi] at hn
    rw [sub_apply, one_apply_eq_self, inner_sub_right, hi,
      orthonormal_iff_ite.mp b.orthonormal, ite_eq_left rfl, map_sub, RCLike.one_re] at hu
    exact ⟨hn, sub_nonneg.mp hu⟩
  let γ : CountableRankRDM := {
    occ := fun n => (μ n).re
    occ_bounds := hbounds
    φ := fun n => ⇑(b n)
    overlap_integrable := fun i j => by
      simpa only [RCLike.inner_apply, mul_comm] using
        L2.integrable_inner (𝕜 := ℂ) (b i) (b j)
    orthonormal := fun i j => by
      simpa only [L2.inner_def, RCLike.inner_apply, mul_comm] using
        orthonormal_iff_ite.mp b.orthonormal i j }
  refine ⟨γ, b, fun _ => rfl, fun n => ?_⟩
  change T (b n) = ((μ n).re : ℂ) • b n
  rw [hreal, hμ]

/-- Finite diagonal sum on every Hilbert basis gives summable occupations. -/
theorem exists_traceClassRDM_of_compact (T : OrbitalL2 →L[ℂ] OrbitalL2)
    (hk : IsCompactOperator T) (h0 : 0 ≤ T) (h1 : T ≤ 1)
    (htrace : ∀ b : HilbertBasis ℕ ℂ OrbitalL2, Summable fun n => (⟪b n, T (b n)⟫_ℂ).re) :
    ∃ (δ : TraceClassRDM) (b : HilbertBasis ℕ ℂ OrbitalL2),
      SpectralRepresentation T δ.toCountableRankRDM b := by
  obtain ⟨γ, b, h⟩ := exists_countableRankRDM_of_compact T hk h0 h1
  have hocc : Summable γ.occ := by
    refine (htrace b).congr fun n => ?_
    rw [h.2, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
    simp
  exact ⟨⟨γ, hocc⟩, b, h⟩

/-- Geometric occupations give genuine infinite rank even at finite trace. -/
theorem exists_traceClassRDM_infinite_support :
    ∃ δ : TraceClassRDM, (∀ n, 0 < δ.occ n) ∧
      ∀ {k : ℕ} (d : FiniteRankRDM k), δ.toCountableRankRDM ≠ d.toCountableRankRDM := by
  obtain ⟨Γ, _, _⟩ := exists_countableRankRDM_of_compact 0 isCompactOperator_zero le_rfl
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one)
  let η : CountableRankRDM := { Γ with
    occ := fun n => (1 / 2 : ℝ) ^ n
    occ_bounds := fun n => ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩ }
  have hp (n) : 0 < η.occ n := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n
  refine ⟨⟨η, summable_geometric_of_lt_one (by norm_num) (by norm_num)⟩, hp, ?_⟩
  intro k d heq
  have hz := d.toCountableRankRDM_occ_eq_zero k le_rfl
  exact (hp k).ne' ((congrArg (fun g : CountableRankRDM => g.occ k) heq).trans hz)

end Stage7C
