import Stage7BridgeRepair.S7DirectTailDecay
import Stage7BridgeRepair.S7SmallScaleSplit

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace PerdewSunSchurPSD6

open MeasureTheory PerdewSunSchurPSD
open scoped ENNReal

/-- Only the direct column at the zero endpoint needs the repaired sign check. -/
def S7TailSlabSpecBoundOK (cs : ComplexCertSpec) (sl : TailSlabData) : Prop :=
  match sl.branch with
  | .zeroEndpoint thi remDen =>
      S7DirectTailSignOK cs sl.Uslab ∧
        zeroTailNonDirectBound cs thi sl.Uslab ≤ (remDen : ℝ)
  | .posEndpoint a0 thi den => posTailSpecBound cs a0 thi sl.Uslab ≤ (den : ℝ)

theorem s7_tailCover_kernelOK {α : ℚ} {slabs : List TailSlabData} {cs : ComplexCertSpec}
    (hcov : TailCoverOK α slabs) (hspec : ∀ sl ∈ slabs, S7TailSlabSpecBoundOK cs sl) :
    ∀ sl ∈ slabs, TailSlabKernelOK sl cs := by
  intro sl hsl
  obtain ⟨_, hok⟩ := tailCoverFrom_mem α 0 true slabs hcov sl hsl
  have hs := hspec sl hsl
  obtain ⟨U, a, branch⟩ := sl
  cases branch with
  | posEndpoint a0 thi den => exact posTailSlabKernelOK_of_specBound cs hok hs
  | zeroEndpoint thi remDen =>
    obtain ⟨hU, _, hthi, hthi1, _, _⟩ := tailSlabOK_zero hok
    have hU' : (0 : ℝ) < U := by exact_mod_cast hU
    have hthi' : (0 : ℝ) ≤ thi := by exact_mod_cast hthi.le
    have hthi1' : (thi : ℝ) ≤ 1 := by exact_mod_cast hthi1
    obtain ⟨hSign, hbound⟩ := hs
    refine ⟨s7_directTailNonpos_of_signOK cs hU' hSign, ?_⟩
    intro t u ht htt huu
    exact (zeroTailNonDirectKernel_le_of_bound cs ht htt hthi' hthi1' hU' huu).trans hbound

/-- The rational tiling and leaf replay must be accompanied by a proof that
each leaf encloses this certificate's scaled residual. -/
def S7CompactInteriorOK (cs : ComplexCertSpec) (s : S6RatSpec) (h : ℝ → ℝ) : Prop :=
  CompactInteriorOK s ∧
  ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
    (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
    u * complexResidual cs s.alpha h t u ≤ s6Eval z.poly t u + (z.rem : ℝ)

/-- Accept the leaf inequality returned by `compactInterior_of_phys_dct` directly. -/
theorem s7_compactInterior_of_enclosures {cs : ComplexCertSpec} {s : S6RatSpec} {h : ℝ → ℝ}
    (hok : CompactInteriorOK s)
    (hencl : ∀ b ∈ s.bands, ∀ z ∈ b.boxes, ∀ t u : ℝ,
      (z.ta : ℝ) < t → t ≤ (z.tb : ℝ) → (z.uc : ℝ) < u → u ≤ (z.ud : ℝ) →
      complexResidual cs s.alpha h t u ≤ (s6Eval z.poly t u + (z.rem : ℝ)) / u) :
    S7CompactInteriorOK cs s h := by
  refine ⟨hok, ?_⟩
  intro b hb z hz t u ht ht' hu hu'
  have hcheck := List.all_eq_true.mp (compactInteriorOK_bands hok) b hb
  have huc := ((s6Box_valid_iff z).mp (bandCheck_boxes hcheck z hz).1).2.2.1
  have hu0 := (show (0 : ℝ) ≤ z.uc by exact_mod_cast huc).trans_lt hu
  rw [mul_comm]
  exact (le_div_iff₀ hu0).mp (hencl b hb z hz t u ht ht' hu hu')

/-- For every matched slab the interval endpoints determine its temporal side. -/
theorem s7_slabSide_of_endpoints (sl : TailSlabData) {t : ℝ}
    (hl : (sl.tlo : ℝ) < t) (hr : t ≤ (sl.thi : ℝ)) : slabSide sl t := by
  obtain ⟨U, a, branch⟩ := sl
  cases branch <;> simp only [TailSlabData.tlo, TailSlabData.thi, Rat.cast_zero, slabSide] at *
  all_goals exact ⟨hl, hr⟩

/-- Join the radial partition, the compact leaves and the per-band tails.
All three regions use the same profile, damping and Hermitian Gram data. -/
theorem s7_reduced_slice {cs : ComplexCertSpec} {s : S6RatSpec} {h : ℝ → ℝ}
    {ps : List S7RadialPanel} (hh : ∀ u, 0 ≤ h u)
    (hcompact : S7CompactInteriorOK cs s h)
    (htail : ∀ sl ∈ s.tailSlabs, S7TailSlabSpecBoundOK cs sl)
    (hsmall : S7SmallScalePartitionOK cs s.small h ps) :
    ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ u > 0,
      kernelResidual s.alpha (complexOffDiagKernel cs) t u ≤
        h u / u + t ^ 7 * (h (t * u) / (t * u)) := by
  obtain ⟨hok, henc⟩ := hcompact
  have hcov := compactInteriorOK_cover hok
  have htK := tailCoverCs_perSlab_sound hcov (s7_tailCover_kernelOK hcov htail)
  intro t ht u hu
  have ht0 := ht.1
  have hpow : t ^ 6 * h (t * u) / u = t ^ 7 * (h (t * u) / (t * u)) := by field_simp
  rw [← hpow]
  have useTail (sl : TailSlabData) (hsl : sl ∈ s.tailSlabs)
      (hl : (sl.tlo : ℝ) < t) (hr : t ≤ (sl.thi : ℝ)) (hU : (sl.Uslab : ℝ) ≤ u) :
      kernelResidual s.alpha (complexOffDiagKernel cs) t u ≤ h u / u + t ^ 6 * h (t * u) / u :=
    (htK sl hsl t u (s7_slabSide_of_endpoints sl hl hr) hU).trans
      (add_nonneg (div_nonneg (hh _) hu.le) (div_nonneg (mul_nonneg (by positivity) (hh _)) hu.le))
  rcases le_or_gt t (s.t0 : ℝ) with hts | hts
  · rcases le_or_gt u (s.small.Uslab : ℝ) with hus | hus
    · have hts' : t ≤ (s.small.t0 : ℝ) := by rw [compactInteriorOK_small_t0 hok]; exact hts
      have hs := s7_smallScale_partition_sound cs s.small h ps hsmall t u ht0 hts' hu hus
      rw [compactInteriorOK_small_alpha hok] at hs
      exact hs
    · have hm := compactInteriorOK_matches hok
      obtain ⟨sl, rest, he⟩ := tailCoverMatchesSpec_cons hm
      obtain ⟨hl, hr, hU⟩ := zeroSlabMatches_elim (tailCoverMatchesSpec_zero hm he)
      exact useTail sl (by rw [he]; exact List.mem_cons_self)
        (by rw [hl, Rat.cast_zero]; exact ht0) (by rw [hr]; exact hts)
        ((show (sl.Uslab : ℝ) ≤ s.small.Uslab by exact_mod_cast hU).trans hus.le)
  · obtain ⟨b, _, hb1, hb2, ⟨sl, hsl, hl, hr, hU⟩, hband⟩ :=
      compactInterior_band_sound s hok (fun t u => u * complexResidual cs s.alpha h t u)
        henc t hts ht.2
    rcases le_or_gt u (b.Uslab : ℝ) with hub | hub
    · have hres := (mul_le_mul_iff_of_pos_left hu).mp ((hband u hu hub).trans_eq (mul_zero u).symm)
      rw [complexResidual_eq_kernelResidual cs _ _ ht0 hu] at hres
      exact (sub_le_iff_le_add'.mp (sub_nonpos.mp hres))
    · exact useTail sl hsl (by rw [hl]; exact hb1) (by rw [hr]; exact hb2)
        ((show (sl.Uslab : ℝ) ≤ b.Uslab by exact_mod_cast hU).trans hub.le)

/-- The target `α` bounds the whole objective. The field `s.alpha` is
the damping used by the three residual checks. -/
structure S7BridgeOK (cs : ComplexCertSpec) (s : S6RatSpec) (h : ℝ → ℝ)
    (ps : List S7RadialPanel) (α : ℝ) : Prop where
  nonneg : ∀ u, 0 ≤ h u
  integrable : IntegrableOn (fun u => u * h u) (Set.Ioi 0)
  interior : S7CompactInteriorOK cs s h
  tail : ∀ sl ∈ s.tailSlabs, S7TailSlabSpecBoundOK cs sl
  small : S7SmallScalePartitionOK cs s.small h ps
  budget : (s.alpha : ℝ) + c0C cs + 4 * Real.pi * (∫ u in Set.Ioi (0 : ℝ), u * h u) ≤ α

variable {N : ℕ} {cs : ComplexCertSpec} {s : S6RatSpec} {h : ℝ → ℝ}
  {ps : List S7RadialPanel} {α : ℝ}

/-- All finite-rank single-spin density matrices, including Slater projectors.
The extended integral allows an infinite density moment. -/
theorem s7_global_exchange_bound_of_repaired_bridge (γ : FiniteRankRDM N)
    (cert : S7BridgeOK cs s h ps α) :
    extendedExchangeMagnitude γ ≤ ENNReal.ofReal α * extendedDensityMoment γ := by
  have ha : (0 : ℝ) < s.alpha := by exact_mod_cast compactInteriorOK_alpha_pos cert.interior.1
  exact (complex_master_of_reduced γ cs s ha h cert.nonneg
    (s7_reduced_slice cert.nonneg cert.interior cert.tail cert.small) cert.integrable).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal cert.budget) bot_le)

/-- The ordinary exchange integral when the density has finite `4/3` moment. -/
theorem s7_global_exchange_bound_real (γ : FiniteRankRDM N) (cert : S7BridgeOK cs s h ps α)
    (hρ : Integrable fun x => density γ x ^ (4 / 3 : ℝ)) :
    exchangeMagnitude γ ≤ α * ∫ x, density γ x ^ (4 / 3 : ℝ) := by
  have ha : 0 ≤ α := le_trans (add_nonneg (add_nonneg
    (by exact_mod_cast (compactInteriorOK_alpha_pos cert.interior.1).le) (c0C_nonneg cs))
    (mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun u hu =>
      mul_nonneg hu.le (cert.nonneg u)))) cert.budget
  let E (z : PairSpace) := coulombHalf z.1 z.2 * exchangeHole γ z.1 z.2
  have hm : AEStronglyMeasurable E := (measurable_const.div
    (measurable_const.mul (measurable_fst.sub measurable_snd).norm)).aestronglyMeasurable.mul
      (exchangeHole_integrable γ).aestronglyMeasurable
  have hn : 0 ≤ᵐ[volume] E := .of_forall fun _ =>
    mul_nonneg (by unfold coulombHalf; positivity) (exchangeHole_nonneg γ _ _)
  have hd (x) : 0 ≤ density γ x ^ (4 / 3 : ℝ) := Real.rpow_nonneg (density_nonneg γ x) _
  have hb := s7_global_exchange_bound_of_repaired_bridge γ cert
  unfold extendedDensityMoment extendedExchangeMagnitude at hb
  rw [← ofReal_integral_eq_lintegral_ofReal hρ (.of_forall hd), ← ENNReal.ofReal_mul ha] at hb
  have hi := (lintegral_ofReal_ne_top_iff_integrable hm hn).mp (hb.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, show (∫ z, E z) = _ from integral_prod E hi] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha (integral_nonneg hd))).mp hb

/-- Two identical spin channels have density `2ρ` and exchange magnitude `2K`. -/
theorem s7_unpolarized_exchange_bound (γ : FiniteRankRDM N) (cert : S7BridgeOK cs s h ps α)
    (hρ : Integrable fun x => density γ x ^ (4 / 3 : ℝ)) :
    2 * exchangeMagnitude γ ≤ α / 2 ^ (1 / 3 : ℝ) *
      ∫ x, (2 * density γ x) ^ (4 / 3 : ℝ) := by
  have he (x : Space) : (2 * density γ x) ^ (4 / 3 : ℝ) =
      (2 * 2 ^ (1 / 3 : ℝ)) * density γ x ^ (4 / 3 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (density_nonneg γ x),
      show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_one]
  simp_rw [he]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (s7_global_exchange_bound_real γ cert hρ)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  field_simp

/-- Exact enhancement relative to the single-spin and unpolarized Dirac coefficients. -/
theorem s7_dirac_enhancement_eq (C : ℝ) :
    (C / 2 ^ (1 / 3 : ℝ)) / (3 / 4 * (3 / Real.pi) ^ (1 / 3 : ℝ)) =
      C / (3 / 4 * (6 / Real.pi) ^ (1 / 3 : ℝ)) := by
  rw [div_div, show (6 / Real.pi : ℝ) = 2 * (3 / Real.pi) by ring,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
  ring

/-- Exact rational objective reported for the 66-block certificate. -/
def s7RecordUpper : ℝ :=
  362975969851102926448794717490187945021870615858801403 /
    332306998946228968225951765070086144000000000000000000

/-- The two numerical thresholds follow from the rational objective alone.
Instantiating the full bridge additionally requires the certificate checks. -/
theorem s7_record_target_conversion :
    s7RecordUpper / 2 ^ (1 / 3 : ℝ) < 867 / 1000 ∧
    s7RecordUpper / (3 / 4 * (6 / Real.pi) ^ (1 / 3 : ℝ)) < 1174 / 1000 := by
  have hcube (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  have hc : 0 ≤ s7RecordUpper := by unfold s7RecordUpper; positivity
  constructor
  · rw [div_lt_iff₀ (by positivity)]
    apply (pow_lt_pow_iff_left₀ hc (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
    rw [mul_pow, hcube 2 (by norm_num)]
    norm_num [s7RecordUpper]
  · rw [div_lt_iff₀ (by positivity)]
    apply (pow_lt_pow_iff_left₀ hc (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
    rw [mul_pow, mul_pow, hcube _ (by positivity), ← mul_div_assoc, ← mul_div_assoc,
      lt_div_iff₀ Real.pi_pos]
    refine (mul_lt_mul_of_pos_left Real.pi_lt_d4 (by unfold s7RecordUpper; positivity)).trans ?_
    norm_num [s7RecordUpper]

end PerdewSunSchurPSD6
