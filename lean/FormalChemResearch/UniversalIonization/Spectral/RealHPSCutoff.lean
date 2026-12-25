module

public import FormalChemResearch.UniversalIonization.Spectral.RealHPSPowerRemoval

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional

open MeasureTheory Filter OAI.CoulombAtom
open scoped Topology InnerProductSpace ContDiff

noncomputable section
variable {N : ℕ}

set_option maxHeartbeats 650000
attribute [-simp] graphComponent_apply
attribute [local irreducible] graphComponent graphFormVector FermionMultiplier.apply
  coulombFormOperator fermionGraph weakGraph fermionGraphValue energy formEnergy

theorem hps_radius_double (k : ℕ) :
    truncationRadius (2*k+1) = 2 * truncationRadius k := by
  unfold truncationRadius
  push_cast
  ring

def hpsDirectionConstant : ℝ :=
  2 * (Real.pi * smoothTransitionBound) ^ 2 + 89/20 * (Real.pi * smoothTransitionBound)

def hpsCutConstant (N : ℕ) : ℝ := 1/2 * N * 3 * hpsDirectionConstant

theorem hpsDirectionConstant_pos : 0 < hpsDirectionConstant := by
  have := smoothTransitionBound_pos
  unfold hpsDirectionConstant
  positivity

theorem hpsCutConstant_pos (hN : 0 < N) : 0 < hpsCutConstant N := by
  have := hpsDirectionConstant_pos
  unfold hpsCutConstant
  positivity

private theorem bound_flux_scalar {M R D w d c dc : ℝ} (hm : 0 ≤ M) (hr : 0 < R) (hd : 0 < D)
    (hw : |w| ≤ 2 * R * M) (ht : |d| ≤ 89/20 * M)
    (hc : |c| ≤ 1) (hg : |dc| ≤ D / R) :
    |w * dc ^ 2 + c * d * dc| ≤ (2 * D ^ 2 + 89/20 * D) / R * M := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_pow, abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul hw (pow_le_pow_left₀ (abs_nonneg _) hg 2) (sq_nonneg _)
    (by positivity)) (mul_le_mul (mul_le_mul hc ht (abs_nonneg _) zero_le_one) hg
    (abs_nonneg _) (by positivity))).trans_eq ?_
  field_simp

private theorem hpsMoment_shift {p : ℝ} (hp : 0 ≤ p) (y : Space) :
    ‖y‖ ^ (p + 1) = ‖y‖ ^ p * ‖y‖ := by
  rw [Real.rpow_add_of_nonneg (norm_nonneg _) hp (by norm_num), Real.rpow_one]

theorem hpsFlux_bound (k : ℕ) (i : Fin N) (a : Fin 3) (x : Configuration N) :
    |hpsFlux k i a 0 x| ≤ hpsDirectionConstant / truncationRadius k *
      (hpsMoment (69/20) x * (truncationMultiplier N (2*k+1)).value x ^ 2) := by
  have hr := truncationRadius_pos k
  have hc := hpsDirectionConstant_pos
  have hm := hpsMoment_nonneg (69/20) x
  by_cases h : hpsFlux k i a 0 x = 0
  · rw [h,abs_zero]; positivity
  have hx (j : Fin N) : ‖x j‖ ≤ 2 * truncationRadius k :=
    (norm_le_pi_norm x j).trans (hpsFlux_support k i a 0 x h).2
  rw [truncation_value_one _ x (fun j => by rw [hps_radius_double]; exact hx j), one_pow, mul_one]
  simp only [hpsFlux, hpsReg_zero]
  apply bound_flux_scalar hm hr (mul_pos Real.pi_pos smoothTransitionBound_pos) _ _
    (truncation_value_le_one k x) (truncation_derivative_scaled k x i a)
  · change |hpsMoment (89/20) x| ≤ _
    rw [abs_of_nonneg (hpsMoment_nonneg (89/20) x)]
    unfold hpsMoment
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [show (89/20 : ℝ) = 69/20 + 1 by norm_num, hpsMoment_shift (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_right (hx j) (Real.rpow_nonneg (norm_nonneg _) _)
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 89/20 * ‖x i‖ ^ (49/20 : ℝ)),
      mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have ha : |x i a| ≤ ‖x i‖ := by simpa using PiLp.norm_apply_le (x i) a
    refine (mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg (norm_nonneg _) _)).trans ?_
    rw [← hpsMoment_shift (by norm_num)]
    norm_num
    exact hpsMoment_ge _ x i

attribute [local irreducible] hpsFlux hpsMoment cutState

private theorem flux_domination (F : fermionGraph N) (k : ℕ) (σ : Spins N)
    (i : Fin N) (a : Fin 3) :
    ∀ᵐ x, ‖hpsFlux k i a 0 x * ‖graphComponent σ none F x‖ ^ 2‖ ≤
      hpsDirectionConstant / truncationRadius k *
        (hpsMoment (69/20) x * ‖graphComponent σ none (cutState F (2*k+1)) x‖ ^ 2) := by
  filter_upwards [cutState_value_sq F (2*k+1) σ] with x hx
  have h := mul_le_mul_of_nonneg_right (hpsFlux_bound k i a x)
    (sq_nonneg ‖graphComponent σ none F x‖)
  simpa only [hx, norm_mul, Real.norm_eq_abs, abs_pow, abs_norm, mul_assoc] using h

theorem hpsFlux_integrable (F : fermionGraph N) (k : ℕ) (σ : Spins N)
    (i : Fin N) (a : Fin 3) :
    Integrable (fun x => hpsFlux k i a 0 x * ‖graphComponent σ none F x‖ ^ 2) := by
  have hw : Continuous (fun x => hpsFlux k i a 0 x) :=
    (hpsFlux_continuous k i a).comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id)
  have hb := (hpsMoment_integrable (p := 69/20) (by norm_num) F (2*k+1) σ).const_mul
    (hpsDirectionConstant / truncationRadius k)
  exact hb.mono' (hw.aestronglyMeasurable.mul (graph_sq_integrable F σ).aestronglyMeasurable)
    (flux_domination F k σ i a)

private theorem flux_integral_le (F : fermionGraph N) (k : ℕ) (σ : Spins N)
    (i : Fin N) (a : Fin 3) :
    |∫ x, hpsFlux k i a 0 x * ‖graphComponent σ none F x‖ ^ 2| ≤
      hpsDirectionConstant / truncationRadius k *
        ∫ x, hpsMoment (69/20) x * ‖graphComponent σ none (cutState F (2*k+1)) x‖ ^ 2 := by
  have h := norm_integral_le_of_norm_le
    ((hpsMoment_integrable (p := 69/20) (by norm_num) F (2*k+1) σ).const_mul
      (hpsDirectionConstant / truncationRadius k)) (flux_domination F k σ i a)
  simpa only [Real.norm_eq_abs, integral_const_mul] using h

private theorem error_sum (f : Spins N → Fin N → Fin 3 → ℝ) (g : Spins N → ℝ)
    (C : ℝ) (h : ∀ σ i a, |f σ i a| ≤ C * g σ) :
    |1/2 * ∑ σ, ∑ i, ∑ a, f σ i a| ≤ 1/2 * N * 3 * C * ∑ σ, g σ := by
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have hσ (σ : Spins N) : |∑ i, ∑ a, f σ i a| ≤ N * (3 * (C * g σ)) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hi (i : Fin N) : |∑ a, f σ i a| ≤ 3 * (C * g σ) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] using Finset.sum_le_sum (s := Finset.univ) fun a _ => h σ i a
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  have hh := (Finset.abs_sum_le_sum_abs (fun σ => ∑ i, ∑ a, f σ i a) Finset.univ).trans
    (Finset.sum_le_sum fun σ _ => hσ σ)
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  simp only [← Finset.mul_sum, mul_assoc]

theorem hpsCutError_bound (F : fermionGraph N) (k : ℕ) :
    |hpsCutError F k| ≤ hpsCutConstant N / truncationRadius k *
      hpsMomentAt (69/20) (cutState F (2*k+1)) := by
  unfold hpsCutConstant
  rw [mul_div_assoc]
  exact error_sum _ _ _ (flux_integral_le F k)

theorem hpsMomentAt_pos (hN : 0 < N) {p : ℝ} (hp : 0 ≤ p)
    (F : fermionGraph N) (k : ℕ) (hm : 0 < ‖fermionGraphValue N (cutState F k)‖ ^ 2) :
    0 < hpsMomentAt p (cutState F k) := by
  let u := cutState F k
  have hi (σ : Spins N) (x : Configuration N) :
      0 ≤ hpsMoment p x * ‖graphComponent σ none u x‖ ^ 2 :=
    mul_nonneg (hpsMoment_nonneg _ _) (sq_nonneg _)
  by_contra! h
  have hz : weightedMass u (hpsMoment p) = 0 :=
    le_antisymm h (weightedMass_nonneg _ (hpsMoment_nonneg _))
  have hσ := (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ => integral_nonneg (hi σ))).mp hz
  have he : ‖fermionGraphValue N u‖ ^ 2 = 0 := by
    rw [← graph_mass_integral]
    apply Finset.sum_eq_zero
    intro σ hσ'
    have ha := (integral_eq_zero_iff_of_nonneg (hi σ) (hpsMoment_integrable hp F k σ)).mp
      (hσ σ hσ')
    apply integral_eq_zero_of_ae
    filter_upwards [ha, configuration_ae_nonsingular N] with x hx hns
    have hpos := (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hns.1 ⟨0,hN⟩)) p).trans_le
      (hpsMoment_ge p x ⟨0,hN⟩)
    exact (mul_eq_zero.mp hx).resolve_left hpos.ne'
  exact (ne_of_gt hm) he

theorem hpsMomentAt_bound {p : ℝ} (hp : 0 ≤ p) (F : fermionGraph N)
    (hn : ‖fermionGraphValue N F‖ ^ 2 = 1) (k : ℕ) :
    hpsMomentAt p (cutState F k) ≤ N * (2 * truncationRadius k) ^ p := by
  let C : ℝ := N * (2 * truncationRadius k) ^ p
  have hr := truncationRadius_pos k
  have hC : 0 ≤ C := by unfold C; positivity
  have hσ (σ : Spins N) :
      (∫ x, hpsMoment p x * ‖graphComponent σ none (cutState F k) x‖ ^ 2) ≤
        C * (∫ x, ‖graphComponent σ none F x‖ ^ 2) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hpsMoment_integrable hp F k σ) ((graph_sq_integrable F σ).const_mul _)
    filter_upwards [cutState_value_sq F k σ, hps_cut_zero F k σ] with x hx hz
    by_cases h : x ∈ hpsBox N k
    · rw [hx, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (hpsMoment_nonneg _ _) (cut_sq_le_one k x)).trans
          (hpsMoment_le hp x ((mem_hpsBox k x).mp h))) (sq_nonneg _)
    · simpa only [hz h, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] using
        mul_nonneg hC (sq_nonneg ‖graphComponent σ none F x‖)
  have h := Finset.sum_le_sum (s := Finset.univ) fun σ _ => hσ σ
  rw [← Finset.mul_sum, graph_mass_integral, hn, mul_one] at h
  exact h

theorem hps_growth_lt : (2 : ℝ) ^ (69/20 : ℝ) < 16 := by
  have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
    (by norm_num : (69/20 : ℝ) < (4 : ℕ))
  rw [Real.rpow_natCast] at h
  norm_num at h
  exact h

/-- The normalized moments are bounded even when the unscaled moments diverge.
    A point close enough to their tail supremum supplies the doubling index. -/
theorem hps_doubling_index (D : ℕ → ℝ) (k₀ : ℕ) (hpos : 0 < D k₀)
    {B : ℝ} (hB : ∀ k, D k ≤ B * (2 * truncationRadius k) ^ (69/20 : ℝ)) :
    ∃ k ≥ k₀, D (2*k+1) ≤ 16 * D k := by
  let v (k : ℕ) := (2 * truncationRadius k) ^ (69/20 : ℝ)
  let S := (fun k => D k / v k) '' Set.Ici k₀
  have hv (k : ℕ) : 0 < v k := by
    have := truncationRadius_pos k
    unfold v
    positivity
  have hmem (k : ℕ) (hk : k₀ ≤ k) : D k / v k ∈ S := ⟨k,hk,rfl⟩
  have hb : BddAbove S := by
    refine ⟨B, ?_⟩
    rintro _ ⟨k,_,rfl⟩
    exact (div_le_iff₀ (hv k)).mpr (hB k)
  have hs : 0 < sSup S :=
    (div_pos hpos (hv _)).trans_le (le_csSup hb (hmem k₀ le_rfl))
  have hlo : (2 : ℝ) ^ (69/20 : ℝ) * sSup S / 16 < sSup S :=
    (div_lt_iff₀ (by norm_num : (0:ℝ) < 16)).mpr (by
      rw [mul_comm (sSup S)]
      exact mul_lt_mul_of_pos_right hps_growth_lt hs)
  obtain ⟨_,⟨k,hk,rfl⟩,h⟩ := exists_lt_of_lt_csSup ⟨_,hmem k₀ le_rfl⟩ hlo
  refine ⟨k,hk,?_⟩
  have h₂ := (div_le_iff₀ (hv (2*k+1))).mp (le_csSup hb (hmem (2*k+1)
    (by change k₀ ≤ k at hk; omega)))
  have he : v (2*k+1) = (2 : ℝ) ^ (69/20 : ℝ) * v k := by
    unfold v
    rw [hps_radius_double, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2)
      (by have := truncationRadius_pos k; positivity)]
  rw [he] at h₂
  have hl := (lt_div_iff₀ (hv k)).mp h
  linarith only [h₂,hl]

def hpsDenominator (F : fermionGraph N) (k : ℕ) := hpsMomentAt (69/20) (cutState F k)

def hpsRatio (u : fermionGraph N) := hpsPairAt (89/20) u / hpsMomentAt (69/20) u

theorem hps_cutoff_with (hN : 0 < N) (F : fermionGraph N)
    (hn : ‖fermionGraphValue N F‖ ^ 2 = 1) {P : ℕ → Prop} (hP : ∀ᶠ k in atTop, P k)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ k, P k ∧ 0 < hpsDenominator F k ∧ |hpsCutError F k| / hpsDenominator F k < δ := by
  have hm := (cutState_mass_tendsto F hn).eventually (eventually_gt_nhds zero_lt_one)
  obtain ⟨m, hm'⟩ := exists_nat_gt (16 * hpsCutConstant N / δ)
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp ((hP.and hm).and (eventually_ge_atTop m))
  have hp (k : ℕ) (hk : k₀ ≤ k) : 0 < hpsDenominator F k :=
    hpsMomentAt_pos hN (p := 69/20) (by norm_num) F k (hk₀ k hk).1.2
  obtain ⟨k,hk,h⟩ := hps_doubling_index (hpsDenominator F) k₀ (hp k₀ le_rfl)
    (B := N) (hpsMomentAt_bound (p := 69/20) (by norm_num) F hn)
  refine ⟨k,(hk₀ k hk).1.1,hp k hk,?_⟩
  have hR := truncationRadius_pos k
  have hr : 16 * hpsCutConstant N / δ < truncationRadius k := by
    have ha : (m : ℝ) ≤ k := by exact_mod_cast (hk₀ k hk).2
    unfold truncationRadius
    linarith
  have hc : hpsCutConstant N / truncationRadius k * 16 < δ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hR]
    linarith only [(div_lt_iff₀ hδ).mp hr]
  rw [div_lt_iff₀ (hp k hk)]
  refine (hpsCutError_bound F k).trans_lt ?_
  refine (mul_le_mul_of_nonneg_left h (div_nonneg (hpsCutConstant_pos hN).le hR.le)).trans_lt ?_
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right hc (hp k hk)

theorem hps_relative_cutoff (hN : 0 < N) (F : fermionGraph N)
    (hn : ‖fermionGraphValue N F‖ ^ 2 = 1) (k₀ : ℕ) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ k ≥ k₀, |‖fermionGraphValue N (cutState F k)‖ ^ 2 - 1| < η ∧
      0 < hpsDenominator F k ∧ |hpsCutError F k| / hpsDenominator F k < δ := by
  have hm : ∀ᶠ k in atTop, |‖fermionGraphValue N (cutState F k)‖ ^ 2 - 1| < η := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (cutState_mass_tendsto F hn) η hη
  obtain ⟨k,⟨hk,ht⟩,hp,hc⟩ := hps_cutoff_with hN F hn ((eventually_ge_atTop k₀).and hm) hδ
  exact ⟨k,hk,ht,hp,hc⟩

theorem hps_kinetic_cutoff (hN : 0 < N) {Z : ℝ} (hZ : 0 < Z) (F : fermionGraph N)
    (hn : ‖fermionGraphValue N F‖ ^ 2 = 1) (L : ℝ) (k₀ : ℕ)
    (h₂ : ∀ᶠ k in atTop, (N : ℝ) * ‖fermionGraphValue N (cutState F k)‖ ^ 2 * L ^ 2 <
      hpsMomentAt 2 (cutState F k)) :
    ∃ k ≥ k₀, (N : ℝ) * ‖fermionGraphValue N (cutState F k)‖ ^ 2 * L ^ 2 <
      hpsMomentAt 2 (cutState F k) ∧ 0 < hpsDenominator F k ∧
      |hpsCutError F k| / hpsDenominator F k < 7521/4000000 * Z * (N : ℝ) ^ (-(2:ℝ)/3) := by
  have hδ : 0 < 7521/4000000 * Z * (N : ℝ) ^ (-(2:ℝ)/3) := by positivity
  obtain ⟨k,⟨hk,ht⟩,hp,hc⟩ := hps_cutoff_with hN F hn ((eventually_ge_atTop k₀).and h₂) hδ
  exact ⟨k,hk,ht,hp,hc⟩

end
end AtomicIonization.Unconditional
