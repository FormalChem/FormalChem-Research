module

public import FormalChemResearch.UniversalIonization.Spectral.RealLiTrial
public import FormalChemResearch.UniversalIonization.Spectral.RealPauliOccupation
public import FormalChemResearch.UniversalIonization.Spectral.RealRiccatiBridge

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional

open MeasureTheory Filter OAI.CoulombAtom RealHamiltonian

attribute [local irreducible] E energy fermionGraph fermionGraphValue graphComponent

open SecondPeriod.HomogeneousFamily in
/-- The diagonal contributes zero, and each unordered pair occurs twice. -/
theorem removalPotential_eq_weightedRepulsion {N : ℕ} (Z β : ℝ) (x : Configuration N) :
    removalPotential Z β x = weightedRepulsion β x - Z * radiusSum x := by
  let f (i j : Fin N) := (‖x i‖^2 + ‖x j‖^2 + β) / ‖x i - x j‖
  have hs (i j : Fin N) : f i j = f j i := by
    dsimp only [f]
    rw [add_comm (‖x i‖^2) (‖x j‖^2), norm_sub_rev]
  have hw : weightedRepulsion β x =
      1/2 * ∑ i, ∑ j, if i ≠ j then f i j else 0 := sum_pairs_half f hs
  rw [hw, removalPotential, radiusSum]
  apply congrArg (fun a : ℝ => 1/2 * a - Z * ∑ i, ‖x i‖)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  · rw [ite_eq_left hij, add_assoc β, add_comm β]

private theorem weightedMass_lower {N : ℕ} (u : fermionGraph N) (w : Configuration N → ℝ)
    {c : ℝ} (hw : ∀ᵐ x, c ≤ w x)
    (hi : ∀ s, Integrable (fun x => w x * ‖graphComponent s none u x‖^2)) :
    c * ‖fermionGraphValue N u‖^2 ≤ weightedMass u w := by
  rw [← graph_mass_integral, Finset.mul_sum, weightedMass]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← integral_const_mul]
  exact integral_mono_ae ((graph_sq_integrable u s).const_mul c) (hi s)
    (hw.mono fun x hx => mul_le_mul_of_nonneg_right hx (sq_nonneg _))

private theorem li_geometry_lower {N : ℕ} (hN : 6 ≤ N) (F : fermionGraph N) (k : ℕ) :
    (N : ℝ) * (89/100) * ‖fermionGraphValue N (cutState F k)‖^2 ≤
      weightedMass (cutState F k) (screenedPotential 3 (1/2) (fun _ => 0)) := by
  have hd : ∀ᵐ x : Configuration N, ∀ i j, i ≠ j → x i ≠ x j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (configuration_pair_ne i j)
  refine weightedMass_lower _ _ ?_ (screenedPotential_integrable 3 (1/2)
    (S := fun _ => 0) continuous_const (B := 0) (by simp) k F)
  filter_upwards [hd] with x hx
  simp only [screenedPotential, Finset.sum_const_zero, sub_zero, removalPotential_eq_weightedRepulsion]
  exact LithiumDianion.li_constant_screen_ge_six N hN x hx

private theorem li_margin_arithmetic {N m q v r : ℝ} (hN : 6 ≤ N) (hm : 0 ≤ m)
    (ho : (N * (-4/5) + 2 * (-5/2 - (-4/5))) * m ≤ q) (hg : N * (89/100) * m ≤ v)
    (hr : q + v - 1/2 * (-7) * m ≤ r) : 16/25 * m ≤ r := by
  -- The margin is 16/25 + (9/100) * (N - 6).
  linarith only [ho, hg, hr, mul_le_mul_of_nonneg_right hN hm]

private theorem li_cutState_margin {n : ℕ} (hN : 6 ≤ n+1) {e : ℝ} {F : fermionGraph (n+1)}
    (hF : WeakEigen 3 e F) (he : e ≤ energy 3 n) (hU : e ≤ -7) (k : ℕ) :
    16/25 * ‖fermionGraphValue (n+1) (cutState F k)‖^2 ≤
      removalConstant (1/2) (n+1) * tailMass F k := by
  have hβ : (0 : ℝ) < 1/2 := by norm_num
  have hS : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  have hr := screened_weighted_removal (by norm_num) hβ hF he hU hS (B := 0) (by simp) k
  have ho := s_channel_occupation_cutState (Z := 3) (τ₀ := -5/2) (θ := -4/5) (τP := -4/5)
    hβ hS (by norm_num) le_rfl liGe6_S0_nonneg liGe6_S1_negIndex_le liGe6_P0_nonneg F k
  have hN' : (6 : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast hN
  exact li_margin_arithmetic hN' (sq_nonneg _) ho (li_geometry_lower hN F k) hr

theorem real_li_not_hasEigenLeThreshold_ge_six :
    ∀ N : ℕ, 6 ≤ N → ¬ AtomicIonization.RealHamiltonian.HasEigenLeThreshold 3 N := by
  rintro (_ | n) hN hEig
  · omega
  obtain ⟨e, he, F, hn, hF⟩ := normalized_threshold_eigenstate hEig
  change e ≤ E 3 n at he
  have hmono : Antitone (E 3) :=
    antitone_nat_of_succ_le fun m => real_hvz_mono 3 (m+1) (Nat.succ_pos m)
  have hU := he.trans ((hmono (show 3 ≤ n by omega)).trans real_li_trial_upper)
  rw [E_eq_variational, Nat.cast_ofNat] at he
  rw [Nat.cast_ofNat] at hF
  have hlim := le_of_tendsto_of_tendsto ((cutState_mass_tendsto F hn).const_mul (16/25))
    ((tailMass_tendsto_zero F).const_mul (removalConstant (1/2) (n+1)))
    (Eventually.of_forall (li_cutState_margin hN hF he hU))
  norm_num at hlim

theorem real_li_ionization_bound_le_five :
    ∀ N : ℕ, 6 ≤ N →
      AtomicIonization.RealHamiltonian.E 3 N = AtomicIonization.RealHamiltonian.E 3 (N - 1) ∧
      ¬ AtomicIonization.RealHamiltonian.HasEigenLeThreshold 3 N := by
  intro N hN
  have h := real_li_not_hasEigenLeThreshold_ge_six N hN
  exact ⟨energy_eq_threshold_of_not_hasEigen (by decide) (by omega) h, h⟩

end AtomicIonization.Unconditional
