module

public import FormalChemResearch.UniversalIonization.Hamiltonian.Lieb
public import FormalChemResearch.UniversalIonization.HeliumDianion.He4TreeData
public import FormalChemResearch.UniversalIonization.Spectral.RealExteriorIMS
public import FormalChemResearch.UniversalIonization.Spectral.RealHe4Exterior
public import FormalChemResearch.UniversalIonization.Spectral.RealHeTrial
public import FormalChemResearch.UniversalIonization.Spectral.RealPauliOccupation
public import FormalChemResearch.UniversalIonization.Spectral.RealRiccatiBridge

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional

open OAI.CoulombAtom MeasureTheory Filter HeliumDianion RealHamiltonian

attribute [local irreducible] E energy fermionGraph fermionGraphValue graphComponent

private theorem he4Screen_bounded : ∃ B : ℝ, ∀ r, 0 ≤ r → ‖he4Screen r‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 11/2)).exists_bound_of_continuousOn
    he4Screen_continuous.continuousOn
  refine ⟨B, fun r hr => ?_⟩
  rcases le_total r (11/2) with h | h
  · exact hB r ⟨hr, h⟩
  rw [he4Screen_tail r h, ← he4Screen_tail (11/2) le_rfl]
  exact hB _ ⟨by norm_num, le_rfl⟩

private theorem he4_potential_eq (x : Configuration 4) :
    he4GeomPotential x =
      screenedPotential 2 4 he4Screen x + 3/10 * he4Moment (minRadius x) := by
  have hmin : he4Radius x (Tuple.sort (he4Radius x) 0) = minRadius x := by
    refine le_antisymm (Finset.le_inf' _ _ ?_) (minRadius_le x _)
    intro i _
    obtain ⟨j, rfl⟩ := (Tuple.sort (he4Radius x)).surjective i
    exact Tuple.monotone_sort (he4Radius x) (Fin.zero_le j)
  delta he4GeomPotential
  rw [hmin, screenedPotential, removalPotential]
  simp only [he4Pair, he4Radius, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private theorem he4_geometry_ae : ∀ᵐ x : Configuration 4,
    25 ≤ screenedPotential 2 4 he4Screen x + 3/10 * he4Moment (minRadius x) := by
  have h (i j : Fin 4) : ∀ᵐ x : Configuration 4, x i = x j → i = j := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ _ => hij
    exact (configuration_pair_ne i j hij).mono fun _ hx he => (hx he).elim
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))] with x hx
  rw [← he4_potential_eq]
  exact he4_geometry_ge_25 x (fun i j => hx i j)

private theorem he4_integral_lower {w : Configuration 4 → ℝ}
    (hw : Integrable w) (hn : ∀ x, 0 ≤ w x)
    (hv : Integrable (fun x => screenedPotential 2 4 he4Screen x * w x))
    (hm : Integrable (fun x => he4Moment (minRadius x) * w x)) :
    25 * (∫ x, w x) ≤ (∫ x, screenedPotential 2 4 he4Screen x * w x) +
      3/10 * ∫ x, he4Moment (minRadius x) * w x := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hv (hm.const_mul _)]
  refine integral_mono_ae (hw.const_mul _) (hv.add (hm.const_mul _)) ?_
  filter_upwards [he4_geometry_ae] with x hx
  simpa only [add_mul, mul_assoc] using mul_le_mul_of_nonneg_right hx (hn x)

set_option maxHeartbeats 1000000 in
private theorem he4_cut_geometry (F : fermionGraph 4) (k : ℕ) :
    25 * ‖fermionGraphValue 4 (cutState F k)‖^2 ≤
      weightedMass (cutState F k) (screenedPotential 2 4 he4Screen) +
        3/10 * weightedMass (cutState F k) (fun x => he4Moment (minRadius x)) := by
  obtain ⟨_, hB⟩ := he4Screen_bounded
  unfold weightedMass
  rw [← graph_mass_integral, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  exact he4_integral_lower (graph_sq_integrable (cutState F k) s) (fun _ => sq_nonneg _)
    (screenedPotential_integrable 2 4 he4Screen_continuous hB k F s)
    (cut_moment_integrable (b := 37/20) (d := 39/25) (by norm_num) (by norm_num)
      F k _ he4Moment_measurable (fun x => (he4Moment_bounds x).1)
      (fun x => (he4Moment_bounds x).2) s)

/-- Combine the four estimates on the same cut state before taking the limit. -/
private theorem he4_cut_gap {e : ℝ} {F : fermionGraph 4} (hF : WeakEigen 2 e F)
    (he : e ≤ energy 2 3) (hU : e ≤ -(143/50)) (k : ℕ) :
    1/50 * ‖fermionGraphValue 4 (cutState F k)‖^2 ≤
      (removalConstant 4 4 + 3/(20*(39/25))) * tailMass F k := by
  obtain ⟨_, hB⟩ := he4Screen_bounded
  have hr := screened_weighted_removal (n := 3) (β := 4) (by norm_num) (by norm_num)
    hF he hU he4Screen_continuous hB k
  have hp := s_channel_occupation_cutState (n := 3) (Z := 2) (β := 4)
    (τ₀ := -21/2) (θ := -771/100) (τP := -69/10)
    (by norm_num) he4Screen_continuous (by norm_num) (by norm_num)
    he4S0_nonneg he4S1_negIndex_le he4P0_nonneg F k
  have hm := he4_cut_moment hF hU real_he4_exterior_form_lower k
  simp only [Nat.reduceAdd, Nat.cast_ofNat] at hr hp
  linarith only [hr, hp, hm, he4_cut_geometry F k]

theorem real_he4_not_hasEigenLeThreshold :
    ¬ AtomicIonization.RealHamiltonian.HasEigenLeThreshold 2 4 := by
  intro h
  obtain ⟨e, he, F, hn, hF⟩ := normalized_threshold_eigenstate h
  have hU := he.trans ((real_hvz_mono 2 3 (by decide)).trans real_he_chandrasekhar_upper)
  have hE := he.trans_eq (E_eq_variational 2 3)
  rw [Nat.cast_ofNat] at hE hF
  have hlim := le_of_tendsto_of_tendsto ((cutState_mass_tendsto F hn).const_mul (1/50))
    ((tailMass_tendsto_zero F).const_mul (removalConstant 4 4 + 3/(20*(39/25))))
    (Eventually.of_forall (he4_cut_gap hF hE hU))
  norm_num at hlim

theorem real_he_ionization_bound_le_three :
    ∀ N : ℕ, 4 ≤ N →
      AtomicIonization.RealHamiltonian.E 2 N = AtomicIonization.RealHamiltonian.E 2 (N - 1) ∧
      ¬ AtomicIonization.RealHamiltonian.HasEigenLeThreshold 2 N := by
  intro N hN
  rcases hN.eq_or_lt with rfl | h
  · exact ⟨energy_eq_threshold_of_not_hasEigen (by decide) (by decide)
      real_he4_not_hasEigenLeThreshold, real_he4_not_hasEigenLeThreshold⟩
  exact real_lieb_bound 2 N (by decide) (by norm_num; omega)

end AtomicIonization.Unconditional
