module

public import FormalChemResearch.UniversalIonization.Screening.FourChannelLower.Part01

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Universal
open MeasureTheory
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1500000
/-- Main physical 3D bridge: any certified four-channel residual for 3 ≤ s ≤ 5 implies
    the universal variational lower bound κ ≤ beta3D s. -/
theorem beta3D_ge_of_four_channel {s κ : ℚ} (hs3 : (3:ℚ) ≤ s) (hs5 : s ≤ 5)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (dict : List FourTerm)
    (hres : ∀ u t : ℝ, 0 ≤ u → |t| ≤ 1 → 0 ≤ scaledFourResidual s κ dict u t)
    (hds : ∀ d ∈ dict, 0 ≤ d.rate ∧ 0 ≤ d.coefficient) :
    ENNReal.ofReal (κ:ℝ) ≤ beta3D (s:ℝ) := by
  have hs3R : (3:ℝ) ≤ (s:ℝ) := by exact_mod_cast hs3
  have hs1 : (1:ℝ) < (s:ℝ) := by linarith
  have hκ0R : (0:ℝ) ≤ (κ:ℝ) := by exact_mod_cast hκ0
  have hκ1R : (κ:ℝ) ≤ 1 := by exact_mod_cast hκ1
  apply le_iInf
  intro trial
  let μ := trial.measure
  let _ : IsProbabilityMeasure μ := trial.probability
  apply (ENNReal.le_div_iff_mul_le (Or.inl trial.moment_pos.ne') (Or.inl trial.moment_finite)).mpr
  -- Split ℝ³ into {0} and S = {x ≠ 0}
  let S : Set Position := {(0 : Position)}ᶜ
  have hSm : MeasurableSet S := (measurableSet_singleton 0).compl
  have h0m : MeasurableSet ({(0 : Position)} : Set Position) := measurableSet_singleton 0
  have hmom_S : ∫⁻ x, radialMomentWeight (s:ℝ) x ∂μ = ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ := by
    rw [← lintegral_add_compl _ hSm]
    have h0 : ∫⁻ x in Sᶜ, radialMomentWeight (s:ℝ) x ∂μ = 0 := by
      have : Sᶜ = {(0 : Position)} := compl_compl _
      rw [this, lintegral_singleton]
      simp [radialMomentWeight, Real.zero_rpow (sub_pos.mpr hs1).ne']
    rw [h0, add_zero]
  -- Cross terms on ({0} × S) and (S × {0})
  have hcross1 : ∫⁻ p in ({(0:Position)} ×ˢ S), coulombWeight (s:ℝ) p ∂(μ.prod μ) =
      μ {0} * (ENNReal.ofReal (1/2) * ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ) := by
    rw [← Measure.prod_restrict, lintegral_prod]
    · have hinner (x : Position) : x ∈ ({(0:Position)} : Set Position) →
          ∫⁻ y in S, coulombWeight (s:ℝ) (x, y) ∂μ =
            ENNReal.ofReal (1/2) * ∫⁻ y in S, radialMomentWeight (s:ℝ) y ∂μ := by
        intro hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply setLIntegral_congr_fun hSm
        intro y hy
        have hy0 : y ≠ 0 := hy
        have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have hd : dist (0 : Position) y = ‖y‖ := by simp [dist_eq_norm]
        simp only [coulombWeight, radialMomentWeight, norm_zero, Real.zero_rpow (by linarith : (s:ℝ) ≠ 0),
          zero_add, hd, ← ENNReal.ofReal_div_of_pos hny]
        rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
        congr 1
        have hpow : ‖y‖^(s:ℝ) = ‖y‖^((s:ℝ) - 1) * ‖y‖ := by
          nth_rw 1 [show (s:ℝ) = ((s:ℝ) - 1) + 1 by ring]
          rw [Real.rpow_add hny, Real.rpow_one]
        rw [hpow]
        field_simp
      rw [setLIntegral_congr_fun h0m hinner, setLIntegral_const, mul_comm]
    · apply Measurable.aemeasurable
      unfold coulombWeight
      exact (ENNReal.measurable_ofReal.comp
        (((measurable_norm.comp measurable_fst).pow_const _ |>.add
          ((measurable_norm.comp measurable_snd).pow_const _)).div_const 2)).div
        (ENNReal.measurable_ofReal.comp (continuous_dist.measurable))
  have hcross2 : ∫⁻ p in (S ×ˢ {(0:Position)}), coulombWeight (s:ℝ) p ∂(μ.prod μ) =
      μ {0} * (ENNReal.ofReal (1/2) * ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ) := by
    rw [← Measure.prod_restrict, lintegral_prod_symm]
    · have hinner (y : Position) : y ∈ ({(0:Position)} : Set Position) →
          ∫⁻ x in S, coulombWeight (s:ℝ) (x, y) ∂μ =
            ENNReal.ofReal (1/2) * ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ := by
        intro hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply setLIntegral_congr_fun hSm
        intro x hx
        have hx0 : x ≠ 0 := hx
        have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hd : dist x (0 : Position) = ‖x‖ := by simp [dist_eq_norm]
        simp only [coulombWeight, radialMomentWeight, norm_zero, Real.zero_rpow (by linarith : (s:ℝ) ≠ 0),
          add_zero, hd, ← ENNReal.ofReal_div_of_pos hnx]
        rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
        congr 1
        have hpow : ‖x‖^(s:ℝ) = ‖x‖^((s:ℝ) - 1) * ‖x‖ := by
          nth_rw 1 [show (s:ℝ) = ((s:ℝ) - 1) + 1 by ring]
          rw [Real.rpow_add hnx, Real.rpow_one]
        rw [hpow]
        field_simp
      rw [setLIntegral_congr_fun h0m hinner, setLIntegral_const, mul_comm]
    · apply Measurable.aemeasurable
      unfold coulombWeight
      exact (ENNReal.measurable_ofReal.comp
        (((measurable_norm.comp measurable_fst).pow_const _ |>.add
          ((measurable_norm.comp measurable_snd).pow_const _)).div_const 2)).div
        (ENNReal.measurable_ofReal.comp (continuous_dist.measurable))
  -- Bound on S ×ˢ S via exhausting annuli A n = {1/(n+1) ≤ ‖x‖ ≤ n+1}
  let A (n : ℕ) : Set Position := {x : Position | 1 / ((n:ℝ) + 1) ≤ ‖x‖ ∧ ‖x‖ ≤ (n:ℝ) + 1}
  have hAm (n : ℕ) : MeasurableSet (A n) :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hA_mono : Monotone A := by
    intro m n hmn x ⟨hlo, hhi⟩
    have hmnR : (m:ℝ) ≤ (n:ℝ) := by exact_mod_cast hmn
    refine ⟨le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) hlo,
      hhi.trans (by linarith)⟩
  have hA_union : ⋃ n, A n = S := by
    ext x
    simp only [Set.mem_iUnion, A, Set.mem_ofPred_eq, S, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨n, hlo, _⟩ hx
      subst hx; simp at hlo; linarith [show (0:ℝ) < 1 / ((n:ℝ) + 1) by positivity]
    · intro hx
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
      obtain ⟨n1, hn1⟩ := exists_nat_gt (1 / ‖x‖)
      obtain ⟨n2, hn2⟩ := exists_nat_gt ‖x‖
      refine ⟨max n1 n2, ?_, ?_⟩
      · have h1 : 1 / ‖x‖ ≤ ((max n1 n2 : ℕ) : ℝ) + 1 := by
          have : (n1 : ℝ) ≤ (max n1 n2 : ℕ) := by exact_mod_cast le_max_left n1 n2
          linarith
        exact (div_le_iff₀ (by positivity)).mpr (by
          have := (div_le_iff₀ hnx).mp h1; linarith)
      · have : (n2 : ℝ) ≤ (max n1 n2 : ℕ) := by exact_mod_cast le_max_right n1 n2
        linarith
  have hA_bound (n : ℕ) :
      ENNReal.ofReal (κ:ℝ) * (μ (A n) * ∫⁻ x in A n, radialMomentWeight (s:ℝ) x ∂μ) ≤
        ∫⁻ p in (S ×ˢ S), coulombWeight (s:ℝ) p ∂(μ.prod μ) := by
    by_cases hμ0 : μ (A n) = 0
    · simp [hμ0]
    · have hμ_top : μ (A n) ≠ ∞ := measure_ne_top μ (A n)
      let ν : Measure Position := (μ (A n))⁻¹ • μ.restrict (A n)
      have hν_prob : IsProbabilityMeasure ν := by
        constructor
        simp [ν, ENNReal.inv_mul_cancel hμ0 hμ_top]
      have hν_supp : ∀ᵐ x ∂ν, 1 / ((n:ℝ) + 1) ≤ ‖x‖ ∧ ‖x‖ ≤ (n:ℝ) + 1 := by
        rw [ae_iff]
        have hcomp : {x : Position | ¬(1 / ((n:ℝ) + 1) ≤ ‖x‖ ∧ ‖x‖ ≤ (n:ℝ) + 1)} = (A n)ᶜ := rfl
        rw [hcomp]
        simp [ν, Measure.restrict_apply (hAm n).compl]
      have hba := four_channel_annulus_lower_bound hs3 hs5 hκ0 dict hres hds
        (r0 := 1 / ((n:ℝ) + 1)) (R0 := (n:ℝ) + 1) (by positivity)
        (by
          have : 1 / ((n:ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          linarith) ν hν_supp
      have hν_mom : ∫⁻ x, radialMomentWeight (s:ℝ) x ∂ν =
          (μ (A n))⁻¹ * ∫⁻ x in A n, radialMomentWeight (s:ℝ) x ∂μ := by
        simp [ν, lintegral_smul_measure]
      have hν_prod : ν.prod ν = ((μ (A n))⁻¹ * (μ (A n))⁻¹) • (μ.prod μ).restrict (A n ×ˢ A n) := by
        dsimp [ν]
        rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.prod_restrict]
      have hν_coul : ∫⁻ p, coulombWeight (s:ℝ) p ∂(ν.prod ν) =
          ((μ (A n))⁻¹ * (μ (A n))⁻¹) * ∫⁻ p in A n ×ˢ A n, coulombWeight (s:ℝ) p ∂(μ.prod μ) := by
        rw [hν_prod, lintegral_smul_measure, smul_eq_mul]
      rw [hν_mom, hν_coul] at hba
      have hmul : (μ (A n) * μ (A n)) * (ENNReal.ofReal (κ:ℝ) *
            ((μ (A n))⁻¹ * ∫⁻ x in A n, radialMomentWeight (s:ℝ) x ∂μ)) ≤
          (μ (A n) * μ (A n)) * (((μ (A n))⁻¹ * (μ (A n))⁻¹) *
            ∫⁻ p in A n ×ˢ A n, coulombWeight (s:ℝ) p ∂(μ.prod μ)) := by gcongr
      have hcancel1 : μ (A n) * μ (A n) * (ENNReal.ofReal (κ:ℝ) *
          ((μ (A n))⁻¹ * ∫⁻ x in A n, radialMomentWeight (s:ℝ) x ∂μ)) =
          ENNReal.ofReal (κ:ℝ) * (μ (A n) * ∫⁻ x in A n, radialMomentWeight (s:ℝ) x ∂μ) := by
        calc μ (A n) * μ (A n) * (ENNReal.ofReal (κ:ℝ) *
              ((μ (A n))⁻¹ * ∫⁻ x in A n, radialMomentWeight (s:ℝ) x ∂μ))
            = ENNReal.ofReal (κ:ℝ) * (μ (A n) * ((μ (A n) * (μ (A n))⁻¹) *
                ∫⁻ x in A n, radialMomentWeight (s:ℝ) x ∂μ)) := by ring
          _ = _ := by rw [ENNReal.mul_inv_cancel hμ0 hμ_top, one_mul]
      have hcancel2 : μ (A n) * μ (A n) * (((μ (A n))⁻¹ * (μ (A n))⁻¹) *
          ∫⁻ p in A n ×ˢ A n, coulombWeight (s:ℝ) p ∂(μ.prod μ)) =
          ∫⁻ p in A n ×ˢ A n, coulombWeight (s:ℝ) p ∂(μ.prod μ) := by
        calc μ (A n) * μ (A n) * (((μ (A n))⁻¹ * (μ (A n))⁻¹) *
              ∫⁻ p in A n ×ˢ A n, coulombWeight (s:ℝ) p ∂(μ.prod μ))
            = (μ (A n) * (μ (A n))⁻¹) * (μ (A n) * (μ (A n))⁻¹) *
                ∫⁻ p in A n ×ˢ A n, coulombWeight (s:ℝ) p ∂(μ.prod μ) := by ring
          _ = _ := by rw [ENNReal.mul_inv_cancel hμ0 hμ_top, one_mul, one_mul]
      rw [hcancel1, hcancel2] at hmul
      refine hmul.trans (lintegral_mono_set ?_)
      have hsub : A n ⊆ S := by rw [← hA_union]; exact Set.subset_iUnion A n
      exact Set.prod_mono hsub hsub
  have hS_bound : ENNReal.ofReal (κ:ℝ) * (μ S * ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ) ≤
      ∫⁻ p in (S ×ˢ S), coulombWeight (s:ℝ) p ∂(μ.prod μ) := by
    have ht1 : Filter.Tendsto (fun n => μ (A n)) Filter.atTop (nhds (μ S)) := by
      rw [← hA_union]
      exact tendsto_measure_iUnion_atTop hA_mono
    have ht2 : Filter.Tendsto (fun n => ∫⁻ x in A n, radialMomentWeight (s:ℝ) x ∂μ)
        Filter.atTop (nhds (∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ)) := by
      have hmom_eq : ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ =
          ⨆ n, ∫⁻ x in A n, radialMomentWeight (s:ℝ) x ∂μ := by
        rw [← hA_union]
        have hind : ∀ x, (⋃ n, A n).indicator (radialMomentWeight (s:ℝ)) x =
            ⨆ n, (A n).indicator (radialMomentWeight (s:ℝ)) x := by
          intro x
          by_cases hx : x ∈ ⋃ n, A n
          · rw [Set.indicator_of_mem hx]
            obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
            apply le_antisymm
            · exact le_iSup_of_le m (by rw [Set.indicator_of_mem hm])
            · exact iSup_le fun n => Set.indicator_le_self' (fun _ _ => bot_le) x
          · rw [Set.indicator_of_notMem hx]
            symm; exact iSup_eq_bot.mpr (fun n => by
              rw [Set.indicator_of_notMem (fun h => hx (Set.mem_iUnion.mpr ⟨n, h⟩))]; rfl)
        simp_rw [← lintegral_indicator (MeasurableSet.iUnion hAm), ← lintegral_indicator (hAm _)]
        simp_rw [hind]
        refine lintegral_iSup (fun n => ?_) (fun m n hmn x => ?_)
        · exact (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)).indicator (hAm n)
        · exact Set.indicator_le_indicator_of_subset (hA_mono hmn) (fun _ => bot_le) x
      rw [hmom_eq]
      exact tendsto_atTop_iSup (fun m n hmn => lintegral_mono_set (hA_mono hmn))
    have ht_prod : Filter.Tendsto
        (fun n => ENNReal.ofReal (κ:ℝ) * (μ (A n) * ∫⁻ x in A n, radialMomentWeight (s:ℝ) x ∂μ))
        Filter.atTop (nhds (ENNReal.ofReal (κ:ℝ) * (μ S * ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ))) := by
      have hm_fin : ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ ≠ ∞ := by
        rw [← hmom_S]; exact trial.moment_finite
      exact (ENNReal.Tendsto.const_mul
        (ENNReal.Tendsto.mul ht1 (Or.inr hm_fin) ht2 (Or.inr (measure_ne_top μ S)))
        (Or.inr ENNReal.ofReal_ne_top))
    exact le_of_tendsto ht_prod (Filter.Eventually.of_forall hA_bound)
  -- Combine disjoint pieces S×S, {0}×S, S×{0} inside univ
  have hdisj12 : Disjoint (S ×ˢ S) ({(0:Position)} ×ˢ S) := by
    rw [Set.disjoint_left]; rintro ⟨x, y⟩ ⟨hx, _⟩ ⟨hx0, _⟩; exact hx hx0
  have hdisj13 : Disjoint ((S ×ˢ S) ∪ ({(0:Position)} ×ˢ S)) (S ×ˢ {(0:Position)}) := by
    rw [Set.disjoint_left]; rintro ⟨x, y⟩ (⟨_, hy⟩ | ⟨_, hy⟩) ⟨_, hy0⟩ <;> exact hy hy0
  have htotal : ∫⁻ p in (S ×ˢ S), coulombWeight (s:ℝ) p ∂(μ.prod μ) +
      ∫⁻ p in ({(0:Position)} ×ˢ S), coulombWeight (s:ℝ) p ∂(μ.prod μ) +
      ∫⁻ p in (S ×ˢ {(0:Position)}), coulombWeight (s:ℝ) p ∂(μ.prod μ) ≤
      ∫⁻ p, coulombWeight (s:ℝ) p ∂(μ.prod μ) := by
    rw [← lintegral_union (h0m.prod hSm) hdisj12, ← lintegral_union (hSm.prod h0m) hdisj13]
    exact setLIntegral_le_lintegral _ _
  have hhalf_add : ENNReal.ofReal (1/2) + ENNReal.ofReal (1/2) = (1 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hκ_le_one : ENNReal.ofReal (κ:ℝ) ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal hκ1R
  have hprob_sum : μ S + μ {0} = 1 := by
    have := measure_add_measure_compl h0m (μ := μ)
    rw [measure_univ] at this
    simpa [S, add_comm] using this
  calc ENNReal.ofReal (κ:ℝ) * ∫⁻ x, radialMomentWeight (s:ℝ) x ∂μ
      = ENNReal.ofReal (κ:ℝ) * ((μ S + μ {0}) * ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ) := by
        rw [hmom_S, hprob_sum, one_mul]
    _ = ENNReal.ofReal (κ:ℝ) * (μ S * ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ) +
        ENNReal.ofReal (κ:ℝ) * (μ {0} * ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ) := by
        rw [add_mul, mul_add]
    _ ≤ ∫⁻ p in (S ×ˢ S), coulombWeight (s:ℝ) p ∂(μ.prod μ) +
        1 * (μ {0} * ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ) :=
        add_le_add hS_bound (by gcongr)
    _ = ∫⁻ p in (S ×ˢ S), coulombWeight (s:ℝ) p ∂(μ.prod μ) +
        ∫⁻ p in ({(0:Position)} ×ˢ S), coulombWeight (s:ℝ) p ∂(μ.prod μ) +
        ∫⁻ p in (S ×ˢ {(0:Position)}), coulombWeight (s:ℝ) p ∂(μ.prod μ) := by
        rw [hcross1, hcross2, one_mul, add_assoc]
        congr 1
        calc μ {0} * ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ
            = μ {0} * ((ENNReal.ofReal (1/2) + ENNReal.ofReal (1/2)) *
                ∫⁻ x in S, radialMomentWeight (s:ℝ) x ∂μ) := by rw [hhalf_add, one_mul]
          _ = _ := by rw [add_mul, mul_add]
    _ ≤ ∫⁻ p, coulombWeight (s:ℝ) p ∂(μ.prod μ) := htotal

end AtomicIonization.Universal
