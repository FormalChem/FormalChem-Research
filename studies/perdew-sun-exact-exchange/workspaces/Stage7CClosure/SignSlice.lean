import Stage7CClosure.SignCover

noncomputable section
namespace Stage7C
open MeasureTheory PerdewSunSchurPSD PerdewSunSchurPSD6

def BandNonpos (b : S6Band) : Prop :=
  ∀ t u : ℝ, (b.tlo : ℝ) < t → t ≤ b.thi → 0 < u → u ≤ b.Uslab →
    u * complexResidual certificate spec.alpha profile t u ≤ 0

theorem cell_at {b : S6Band} (hb : b ∈ spec.bands) {t u : ℝ}
    (ht : (b.tlo : ℝ) < t) (ht' : t ≤ b.thi) (hu : 0 < u) (hu' : u ≤ b.Uslab) :
    ∃ z ∈ b.boxes, t ∈ Set.Ioc (z.ta : ℝ) z.tb ∧ u ∈ Set.Ioc (z.uc : ℝ) z.ud := by
  have hc := List.all_eq_true.mp (compactInteriorOK_bands compact_ok) b hb
  obtain ⟨v,hv,h₁,h₂⟩ := chainCheck_sound _ _ _ (bandCheck_chain hc) u
    (by simpa only [Rat.cast_zero] using hu) hu'
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
  obtain ⟨_,ha,hb',_⟩ := bandCheck_boxes hc z hz
  exact ⟨z,hz,⟨ha.symm ▸ ht,hb'.symm ▸ ht'⟩,h₁,h₂⟩

theorem bandNonpos_of_leaves {b : S6Band} (hb : b ∈ spec.bands)
    (h : ∀ z ∈ b.boxes, LeafNonpos z) : BandNonpos b := by
  intro t u ht ht' hu hu'
  obtain ⟨z,hz,h₁,h₂⟩ := cell_at hb ht ht' hu hu'
  exact h z hz t u h₁.1 h₁.2 h₂.1 h₂.2

def ReducedSlice : Prop :=
  ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ u > 0,
    kernelResidual spec.alpha (complexOffDiagKernel certificate) t u ≤
      profile u / u + t ^ 7 * (profile (t * u) / (t * u))

/-- Retain the certified tiling, small-scale estimate and tails. In the
compact region the master inequality needs only the sign on each band. -/
theorem slice_of_band_sign {t u : ℝ} {s : S6RatSpec} {cs : ComplexCertSpec} {f : ℝ → ℝ}
    {ps : List S7RadialPanel} (hn : ∀ x, 0 ≤ f x) (hok : CompactInteriorOK s)
    (htail : ∀ sl ∈ s.tailSlabs, S7TailSlabSpecBoundOK cs sl)
    (hsmall : S7SmallScalePartitionOK cs s.small f ps)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) (hu : 0 < u)
    (h : ∀ b ∈ s.bands, (b.tlo : ℝ) < t → t ≤ b.thi → u ≤ b.Uslab →
      u * complexResidual cs s.alpha f t u ≤ 0) :
    kernelResidual s.alpha (complexOffDiagKernel cs) t u ≤
        f u / u + t ^ 7 * (f (t * u) / (t * u)) := by
  have hcov := compactInteriorOK_cover hok
  have htK := tailCoverCs_perSlab_sound hcov (s7_tailCover_kernelOK hcov htail)
  have hm := compactInteriorOK_matches hok
  obtain ⟨sl₀,rest,he⟩ := tailCoverMatchesSpec_cons hm
  have ht0 := ht.1
  have hpow : t ^ 6 * f (t * u) / u = t ^ 7 * (f (t * u) / (t * u)) := by
    field_simp
  rw [← hpow]
  have useTail (sl : TailSlabData) (hsl : sl ∈ s.tailSlabs)
      (hl : (sl.tlo : ℝ) < t) (hr : t ≤ (sl.thi : ℝ)) (hU : (sl.Uslab : ℝ) ≤ u) :
      kernelResidual s.alpha (complexOffDiagKernel cs) t u ≤
        f u / u + t ^ 6 * f (t * u) / u :=
    (htK sl hsl t u (s7_slabSide_of_endpoints sl hl hr) hU).trans
      (add_nonneg (div_nonneg (hn _) hu.le)
        (div_nonneg (mul_nonneg (by positivity) (hn _)) hu.le))
  rcases le_or_gt t (s.t0 : ℝ) with hs | hs
  · rcases le_or_gt u (s.small.Uslab : ℝ) with hv | hv
    · have hy := s7_smallScale_partition_sound cs s.small f
        ps hsmall t u ht0 (by rw [compactInteriorOK_small_t0 hok]; exact hs) hu hv
      rw [compactInteriorOK_small_alpha hok] at hy
      exact hy
    · obtain ⟨hl,hr,hU⟩ := zeroSlabMatches_elim (tailCoverMatchesSpec_zero hm he)
      exact useTail sl₀ (by rw [he]; exact List.mem_cons_self)
        (by rw [hl,Rat.cast_zero]; exact ht0) (by rw [hr]; exact hs)
        ((show (sl₀.Uslab : ℝ) ≤ s.small.Uslab by exact_mod_cast hU).trans hv.le)
  obtain ⟨v,hv,hl,hr⟩ := chainCheck_sound (s.bands.map fun b : S6Band => (b.tlo,b.thi))
    s.t0 1 (by simpa [replayTree] using compactInteriorOK_tree hok) t hs (by simpa using ht.2)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
  rcases le_or_gt u (b.Uslab : ℝ) with hub | hub
  · have hres := (mul_le_mul_iff_of_pos_left hu).mp
      ((h b hb hl hr hub).trans_eq (mul_zero u).symm)
    rw [complexResidual_eq_kernelResidual cs _ _ ht0 hu] at hres
    exact sub_le_iff_le_add'.mp (sub_nonpos.mp hres)
  · obtain ⟨sl,hsl,h₁,h₂,h₃⟩ := bandsMatchedByTail_elim
      (tailCoverMatchesSpec_bands hm he) b hb
    exact useTail sl (by rw [he]; exact List.mem_cons_of_mem _ hsl)
      (by rw [h₁]; exact hl) (by rw [h₂]; exact hr)
      ((show (sl.Uslab : ℝ) ≤ b.Uslab by exact_mod_cast h₃).trans hub.le)

theorem reduced_slice_of_sign (h : ∀ b ∈ spec.bands, BandNonpos b) : ReducedSlice :=
  fun t ht u hu => slice_of_band_sign profile_nonneg compact_ok tail_unconditional small ht hu
    (fun b hb hl hr => h b hb t u hl hr hu)

theorem ReducedSlice.leaf {b : S6Band} {z : S6Box} (h : ReducedSlice)
    (hb : b ∈ spec.bands) (hz : z ∈ b.boxes) : LeafNonpos z := by
  intro t u ht ht' hu hu'
  obtain ⟨ha,_,hb',hc,_⟩ := corners hb hz
  have ht0 := ha.trans ht
  have hu0 := hc.trans_lt hu
  have hpow : t ^ 6 * profile (t * u) / u = t ^ 7 * (profile (t * u) / (t * u)) := by
    field_simp
  rw [complexResidual_eq_kernelResidual certificate _ _ ht0 hu0,hpow]
  exact mul_nonpos_of_nonneg_of_nonpos hu0.le
    (sub_nonpos.mpr (sub_le_iff_le_add'.mpr (h t ⟨ht0,ht'.trans hb'⟩ u hu0)))

variable {N : ℕ}

theorem extended_exchange_of_slice (h : ReducedSlice) (γ : FiniteRankRDM N) :
    extendedExchangeMagnitude γ ≤ ENNReal.ofReal C * extendedDensityMoment γ := by
  have ha : (0 : ℝ) < spec.alpha := by exact_mod_cast compactInteriorOK_alpha_pos compact_ok
  exact (complex_master_of_reduced γ certificate spec ha profile profile_nonneg h
    profile_integral.1).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal budget) bot_le)

theorem exchange_of_slice (h : ReducedSlice) (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4 / 3 : ℝ)) :
    exchangeMagnitude γ ≤ C * ∫ x, density γ x ^ (4 / 3 : ℝ) := by
  have ha : 0 ≤ C := by unfold C; positivity
  let E (z : PairSpace) := coulombHalf z.1 z.2 * exchangeHole γ z.1 z.2
  have hm : AEStronglyMeasurable E := (measurable_const.div
    (measurable_const.mul (measurable_fst.sub measurable_snd).norm)).aestronglyMeasurable.mul
      (exchangeHole_integrable γ).aestronglyMeasurable
  have hn : 0 ≤ᵐ[volume] E := .of_forall fun _ =>
    mul_nonneg (by unfold coulombHalf; positivity) (exchangeHole_nonneg γ _ _)
  have hd (x) : 0 ≤ density γ x ^ (4 / 3 : ℝ) := Real.rpow_nonneg (density_nonneg γ x) _
  have hb := extended_exchange_of_slice h γ
  unfold extendedDensityMoment extendedExchangeMagnitude at hb
  rw [← ofReal_integral_eq_lintegral_ofReal hρ (.of_forall hd), ← ENNReal.ofReal_mul ha] at hb
  have hi := (lintegral_ofReal_ne_top_iff_integrable hm hn).mp (hb.trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, show (∫ z, E z) = _ from integral_prod E hi] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha (integral_nonneg hd))).mp hb

theorem unpolarized_of_slice (h : ReducedSlice) (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4 / 3 : ℝ)) :
    2 * exchangeMagnitude γ ≤ C / 2 ^ (1 / 3 : ℝ) *
      ∫ x, (2 * density γ x) ^ (4 / 3 : ℝ) := by
  have he (x : Space) : (2 * density γ x) ^ (4 / 3 : ℝ) =
      (2 * 2 ^ (1 / 3 : ℝ)) * density γ x ^ (4 / 3 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (density_nonneg γ x),
      show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_one]
  simp_rw [he]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (exchange_of_slice h γ hρ)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  field_simp

end Stage7C
