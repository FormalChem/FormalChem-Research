module

public import FormalChemResearch.UniversalIonization.Spectral.RealFluorineExterior
public import FormalChemResearch.UniversalIonization.Spectral.RealSlaterCondon
public import FormalChemResearch.UniversalIonization.Spectral.RealLiGe6Main
public import FormalChemResearch.UniversalIonization.SecondPeriod.RiccatiDataBC
public import FormalChemResearch.UniversalIonization.SecondPeriod.RiccatiDataNO
public import FormalChemResearch.UniversalIonization.SecondPeriod.RiccatiDataFNe

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional

open MeasureTheory Filter OAI.CoulombAtom RealHamiltonian
open SecondPeriod SecondPeriod.HomogeneousFamily SecondPeriod.GeneralRiccati
open SecondPeriod.SlaterTrials SecondPeriod.RiccatiData

attribute [local irreducible] E energy fermionGraph fermionGraphValue graphComponent
set_option maxHeartbeats 1000000

theorem certified {Z : ℕ} {beta : ℚ} {cert : RiccatiCert Z beta}
    (h : RiccatiCertValid cert) :
    screenedIndex Z (fun _ => 0) beta cert.ell cert.tau ≤ (cert.cuts.length : ℕ∞) :=
  general_riccati_negIndex_le cert h

theorem higher_channels {Z : ℕ} {beta : ℚ} {cert : RiccatiCert Z beta}
    (h : RiccatiCertValid cert) (hcut : cert.cuts = []) (ell : ℕ) (hell : cert.ell ≤ ell) :
    screenedIndex Z (fun _ => 0) beta ell cert.tau = 0 := by
  apply nonpos_iff_eq_zero.mp
  have hi := certified h
  rw [hcut] at hi
  exact (negIndexComplex_mono_ell (Rat.cast_pos.mpr h.1.1) continuous_const hell).trans hi

private theorem neutral_upper {Z n : ℕ} (hn : Z ≤ n) {U : ℝ} (hU : E Z Z ≤ U) :
    E Z n ≤ U := by
  have hm : Antitone (E Z) :=
    antitone_nat_of_succ_le fun m => real_hvz_mono Z (m+1) (Nat.succ_pos m)
  exact (hm hn).trans hU

private theorem geom_lower {N : ℕ} (Z β g : ℝ) (F : fermionGraph N) (k : ℕ)
    (hg : ∀ x : Configuration N, (∀ i j, i ≠ j → x i ≠ x j) →
      (N:ℝ)*g ≤ weightedRepulsion β x - Z*radiusSum x) :
    (N:ℝ)*g * ‖fermionGraphValue N (cutState F k)‖^2 ≤
      weightedMass (cutState F k) (screenedPotential Z β (fun _ => 0)) := by
  have hd : ∀ᵐ x : Configuration N, ∀ i j, i ≠ j → x i ≠ x j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (configuration_pair_ne i j)
  rw [← graph_mass_integral, Finset.mul_sum, weightedMass]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← integral_const_mul]
  refine integral_mono_ae ((graph_sq_integrable _ s).const_mul _)
    (screenedPotential_integrable Z β (S := fun _ => 0) continuous_const (B := 0) (by simp) k F s) ?_
  filter_upwards [hd] with x hx
  simp only [screenedPotential,Finset.sum_const_zero,sub_zero,removalPotential_eq_weightedRepulsion]
  exact mul_le_mul_of_nonneg_right (hg x hx) (sq_nonneg _)

theorem real_constant_screen_nonbinding {Z : ℕ}
    (hZ : 4 ≤ Z) (hZ' : Z ≤ 10) (N₀ : ℕ) (hN0 : Z+1 ≤ N₀)
    (trial : Trial) (beta U floor : ℚ) (s p : List ℚ) (g : ℝ)
    (hs1 : 0 < trial.s1) (hs2 : 0 < trial.s2) (hp : 0 < trial.p)
    (hU : trial.energy Z ≤ U) (hBeta : 0 < beta)
    (hOccupation : OccupationBounds (screenedIndex Z (fun _ => 0)) beta floor s p)
    (hGeom : ∀ N : ℕ, N₀ ≤ N → ∀ x : Configuration N,
      (∀ i j, i ≠ j → x i ≠ x j) → (N:ℝ)*g ≤ weightedRepulsion beta x-Z*radiusSum x)
    (hSlope : 0 ≤ (floor:ℝ)+g)
    (hMargin : 0 < occupationLower N₀ floor s p+(N₀:ℝ)*g-(beta:ℝ)*U) :
    ∀ N : ℕ, N₀ ≤ N → E Z N = E Z (N-1) ∧ ¬ HasEigenLeThreshold Z N := by
  rintro (_ | n) hN
  · omega
  suffices h : ¬ HasEigenLeThreshold Z (n+1) from
    ⟨energy_eq_threshold_of_not_hasEigen (by omega) (by omega) h,h⟩
  intro hEig
  obtain ⟨e,he,F,hn,hF⟩ := normalized_threshold_eigenstate hEig
  change e ≤ E Z n at he
  have htrial : E Z Z ≤ (U:ℝ) :=
    (real_secondPeriod_trial_exact Z trial hZ hZ' hs1 hs2 hp).trans (Rat.cast_le.mpr hU)
  have hu := he.trans (neutral_upper (by omega) htrial)
  rw [E_eq_variational] at he
  let margin := occupationLower (n+1) floor s p + ((n+1:ℕ):ℝ)*g - (beta:ℝ)*U
  have hm : 0 < margin := by
    have hReal : (N₀:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast hN
    have h := mul_nonneg (sub_nonneg.mpr hReal) hSlope
    unfold margin
    unfold occupationLower at *
    nlinarith only [h,hMargin]
  have hlim := le_of_tendsto_of_tendsto ((cutState_mass_tendsto F hn).const_mul margin)
    ((tailMass_tendsto_zero F).const_mul (removalConstant beta (n+1))) (by
      refine Eventually.of_forall fun k => ?_
      have hr := screened_weighted_removal (Nat.cast_nonneg Z) (Rat.cast_pos.mpr hBeta)
        hF he hu (S := fun _ => 0) continuous_const (B := 0) (by simp) k
      have ho := sp_channel_occupation_cutState hBeta continuous_const hOccupation F k
      have hg := geom_lower Z beta g F k (hGeom _ hN)
      dsimp only [margin] at hr ⊢
      linarith only [hr,ho,hg])
  rw [mul_one,mul_zero] at hlim
  exact hm.not_ge hlim

-- Keep the concrete index opaque while matching the scalar certificate entries.
attribute [local irreducible] screenedIndex

section Channels
variable {idx : ℝ → ℕ → ℝ → ℕ∞} {β θ a b : ℚ}

theorem s_bounds (ha : a < b) (hb : b < θ)
    (h0 : idx β 0 a ≤ 0) (h1 : idx β 0 b ≤ 1) (h2 : idx β 0 θ ≤ 2) :
    ChannelBounds idx β θ 0 [a,b] := by
  refine ⟨?_,h2,List.isChain_pair.mpr ha,?_⟩
  · intro entry h
    simp only [List.zipIdx_cons,List.zipIdx_nil,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl
    · exact h0
    · exact h1
  · simp [ha.trans hb,hb]

private theorem p_bounds (ha : a < θ) (h0 : idx β 1 a ≤ 0) (h1 : idx β 1 θ ≤ 1) :
    ChannelBounds idx β θ 1 [a] := by
  refine ⟨?_,h1,.singleton _,by simp [ha]⟩
  intro entry h
  simp only [List.zipIdx_cons,List.zipIdx_nil,List.mem_singleton] at h
  subst entry
  exact h0

private theorem p_empty (h : idx β 1 θ ≤ 0) : ChannelBounds idx β θ 1 [] :=
  ⟨by simp,h,by simp,by simp⟩

end Channels

private theorem boron_occupation :
    OccupationBounds (screenedIndex (5:ℕ) (fun _ => 0)) (1 / 2) (-43 / 100)
      [(-159 / 25), (-32 / 25)] [(-59 / 100)] := by
  refine ⟨?_, ?_, ?_⟩
  · exact s_bounds (by decide +kernel) (by decide +kernel)
      (certified (cert := certBS0) certBS0_valid)
      (certified (cert := certBS1) certBS1_valid)
      (certified (cert := certBS2) certBS2_valid)
  · exact p_bounds (by decide +kernel)
      (certified (cert := certBP0) certBP0_valid)
      (certified (cert := certBP1) certBP1_valid)
  · intro ell hell
    exact higher_channels (cert := certBD0) certBD0_valid rfl ell (by change 2 ≤ ell; omega)

theorem real_boron_ionization_bound_le_8 :
    ∀ N : ℕ, 9 ≤ N →
      AtomicIonization.RealHamiltonian.E 5 N = AtomicIonization.RealHamiltonian.E 5 (N - 1) ∧
      ¬ AtomicIonization.RealHamiltonian.HasEigenLeThreshold 5 N := by
  refine real_constant_screen_nonbinding (by decide +kernel) (by decide +kernel) 9 (by decide +kernel)
    boronTrial (1 / 2) boronUpper (-43 / 100) [(-159 / 25), (-32 / 25)] [(-59 / 100)] (83/50)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) boron_trial_upper (by decide +kernel)
    boron_occupation ?_ (by norm_num) ?_
  · intro N hN x hdist
    have h := boron_constant_screen N hN x hdist
    norm_num at h ⊢
    exact h
  · norm_num [occupationLower, boronUpper]

private theorem carbon_occupation :
    OccupationBounds (screenedIndex (6:ℕ) (fun _ => 0)) (7 / 20) (-43 / 100)
      [(-641 / 100), (-129 / 100)] [(-3 / 5)] := by
  refine ⟨?_, ?_, ?_⟩
  · exact s_bounds (by decide +kernel) (by decide +kernel)
      (certified (cert := certCS0) certCS0_valid)
      (certified (cert := certCS1) certCS1_valid)
      (certified (cert := certCS2) certCS2_valid)
  · exact p_bounds (by decide +kernel)
      (certified (cert := certCP0) certCP0_valid)
      (certified (cert := certCP1) certCP1_valid)
  · intro ell hell
    exact higher_channels (cert := certCD0) certCD0_valid rfl ell (by change 2 ≤ ell; omega)

theorem real_carbon_ionization_bound_le_9 :
    ∀ N : ℕ, 10 ≤ N →
      AtomicIonization.RealHamiltonian.E 6 N = AtomicIonization.RealHamiltonian.E 6 (N - 1) ∧
      ¬ AtomicIonization.RealHamiltonian.HasEigenLeThreshold 6 N := by
  refine real_constant_screen_nonbinding (by decide +kernel) (by decide +kernel) 10 (by decide +kernel)
    carbonTrial (7 / 20) carbonUpper (-43 / 100) [(-641 / 100), (-129 / 100)] [(-3 / 5)] (123/100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) carbon_trial_upper (by decide +kernel)
    carbon_occupation ?_ (by norm_num) ?_
  · intro N hN x hdist
    have h := carbon_constant_screen N hN x hdist
    norm_num at h ⊢
    exact h
  · norm_num [occupationLower, carbonUpper]

private theorem nitrogen_occupation :
    OccupationBounds (screenedIndex (7:ℕ) (fun _ => 0)) (1 / 4) (-43 / 100)
      [(-156 / 25), (-63 / 50)] [(-14 / 25)] := by
  refine ⟨?_, ?_, ?_⟩
  · exact s_bounds (by decide +kernel) (by decide +kernel)
      (certified (cert := certNS0) certNS0_valid)
      (certified (cert := certNS1) certNS1_valid)
      (certified (cert := certNS2) certNS2_valid)
  · exact p_bounds (by decide +kernel)
      (certified (cert := certNP0) certNP0_valid)
      (certified (cert := certNP1) certNP1_valid)
  · intro ell hell
    exact higher_channels (cert := certND0) certND0_valid rfl ell (by change 2 ≤ ell; omega)

theorem real_nitrogen_ionization_bound_le_10 :
    ∀ N : ℕ, 11 ≤ N →
      AtomicIonization.RealHamiltonian.E 7 N = AtomicIonization.RealHamiltonian.E 7 (N - 1) ∧
      ¬ AtomicIonization.RealHamiltonian.HasEigenLeThreshold 7 N := by
  refine real_constant_screen_nonbinding (by decide +kernel) (by decide +kernel) 11 (by decide +kernel)
    nitrogenTrial (1 / 4) nitrogenUpper (-43 / 100) [(-156 / 25), (-63 / 50)] [(-14 / 25)] (41/50)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) nitrogen_trial_upper (by decide +kernel)
    nitrogen_occupation ?_ (by norm_num) ?_
  · intro N hN x hdist
    have h := nitrogen_constant_screen N hN x hdist
    norm_num at h ⊢
    exact h
  · norm_num [occupationLower, nitrogenUpper]

private theorem oxygen_occupation :
    OccupationBounds (screenedIndex (8:ℕ) (fun _ => 0)) (3 / 20) (-2 / 5)
      [(-123 / 25), (-49 / 50)] [] := by
  refine ⟨?_, ?_, ?_⟩
  · exact s_bounds (by decide +kernel) (by decide +kernel)
      (certified (cert := certOS0) certOS0_valid)
      (certified (cert := certOS1) certOS1_valid)
      (certified (cert := certOS2) certOS2_valid)
  · exact p_empty (certified (cert := certOP0) certOP0_valid)
  · intro ell hell
    exact higher_channels (cert := certOP0) certOP0_valid rfl ell (by change 1 ≤ ell; omega)

theorem real_oxygen_ionization_bound_le_11 :
    ∀ N : ℕ, 12 ≤ N →
      AtomicIonization.RealHamiltonian.E 8 N = AtomicIonization.RealHamiltonian.E 8 (N - 1) ∧
      ¬ AtomicIonization.RealHamiltonian.HasEigenLeThreshold 8 N := by
  refine real_constant_screen_nonbinding (by decide +kernel) (by decide +kernel) 12 (by decide +kernel)
    oxygenTrial (3 / 20) oxygenUpper (-2 / 5) [(-123 / 25), (-49 / 50)] [] (53/100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) oxygen_trial_upper (by decide +kernel)
    oxygen_occupation ?_ (by norm_num) ?_
  · intro N hN x hdist
    have h := oxygen_constant_screen N hN x hdist
    norm_num at h ⊢
    exact h
  · norm_num [occupationLower, oxygenUpper]

private theorem fluorine_thirteen_occupation :
    OccupationBounds (screenedIndex (9:ℕ) (fun _ => 0)) (7 / 50) (-49 / 125)
      [(-1147 / 200), (-141 / 125)] [(-419 / 1000)] := by
  refine ⟨?_, ?_, ?_⟩
  · exact s_bounds (by decide +kernel) (by decide +kernel)
      (certified (cert := certF13S0) certF13S0_valid)
      (certified (cert := certF13S1) certF13S1_valid)
      (certified (cert := certF13S2) certF13S2_valid)
  · exact p_bounds (by decide +kernel)
      (certified (cert := certF13P0) certF13P0_valid)
      (certified (cert := certF13P1) certF13P1_valid)
  · intro ell hell
    exact higher_channels (cert := certF13D0) certF13D0_valid rfl ell (by change 2 ≤ ell; omega)

private theorem fluorine_occupation :
    OccupationBounds (screenedIndex (9:ℕ) (fun _ => 0)) (4 / 25) (-7 / 10)
      [(-137 / 20), (-3 / 2)] [] := by
  refine ⟨?_, ?_, ?_⟩
  · exact s_bounds (by decide +kernel) (by decide +kernel)
      (certified (cert := certFS0) certFS0_valid)
      (certified (cert := certFS1) certFS1_valid)
      (certified (cert := certFS2) certFS2_valid)
  · exact p_empty (certified (cert := certFP0) certFP0_valid)
  · intro ell hell
    exact higher_channels (cert := certFD0) certFD0_valid rfl ell (by change 2 ≤ ell; omega)

private theorem fluorine_ge_fourteen :
    ∀ N : ℕ, 14 ≤ N →
      AtomicIonization.RealHamiltonian.E 9 N = AtomicIonization.RealHamiltonian.E 9 (N - 1) ∧
      ¬ AtomicIonization.RealHamiltonian.HasEigenLeThreshold 9 N := by
  refine real_constant_screen_nonbinding (by decide +kernel) (by decide +kernel) 14 (by decide +kernel)
    fluorineTrial (4 / 25) fluorineUpper (-7 / 10) [(-137 / 20), (-3 / 2)] [] (29/25)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) fluorine_trial_upper (by decide +kernel)
    fluorine_occupation ?_ (by norm_num) ?_
  · intro N hN x hdist
    have h := fluorine_constant_screen N hN x hdist
    norm_num at h ⊢
    exact h
  · norm_num [occupationLower, fluorineUpper]

private theorem neon_occupation :
    OccupationBounds (screenedIndex (10:ℕ) (fun _ => 0)) (3 / 25) (-3 / 5)
      [(-127 / 20), (-7 / 5)] [] := by
  refine ⟨?_, ?_, ?_⟩
  · exact s_bounds (by decide +kernel) (by decide +kernel)
      (certified (cert := certNeS0) certNeS0_valid)
      (certified (cert := certNeS1) certNeS1_valid)
      (certified (cert := certNeS2) certNeS2_valid)
  · exact p_empty (certified (cert := certNeP0) certNeP0_valid)
  · intro ell hell
    exact higher_channels (cert := certNeD0) certNeD0_valid rfl ell (by change 2 ≤ ell; omega)

theorem real_neon_ionization_bound_le_14 :
    ∀ N : ℕ, 15 ≤ N →
      AtomicIonization.RealHamiltonian.E 10 N = AtomicIonization.RealHamiltonian.E 10 (N - 1) ∧
      ¬ AtomicIonization.RealHamiltonian.HasEigenLeThreshold 10 N := by
  refine real_constant_screen_nonbinding (by decide +kernel) (by decide +kernel) 15 (by decide +kernel)
    neonTrial (3 / 25) neonUpper (-3 / 5) [(-127 / 20), (-7 / 5)] [] (17/20)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) neon_trial_upper (by decide +kernel)
    neon_occupation ?_ (by norm_num) ?_
  · intro N hN x hdist
    have h := neon_constant_screen N hN x hdist
    norm_num at h ⊢
    exact h
  · norm_num [occupationLower, neonUpper]

private theorem removal_permute {N : ℕ} (Z β : ℝ) (x : Configuration N)
    (π : Equiv.Perm (Fin N)) : removalPotential Z β (x ∘ π) = removalPotential Z β x := by
  unfold removalPotential
  let f := fun i j => (β + ‖x i‖^2 + ‖x j‖^2) / ‖x i - x j‖
  have hp : (∑ i, ∑ j, f (π i) (π j)) = ∑ i, ∑ j, f i j := by
    simp_rw [Equiv.sum_comp π (f _)]
    exact Equiv.sum_comp π (fun i => ∑ j, f i j)
  exact congrArg₂ (· - ·) (congrArg ((1/2:ℝ) * ·) hp)
    (congrArg (Z * ·) (Equiv.sum_comp π (fun i => ‖x i‖)))

def gap : ℝ := fluorineExteriorGap
private lemma gap_pos : 0 < gap := by norm_num [gap,fluorineExteriorGap]

private theorem fluorine_geometry : ∀ᵐ x : Configuration 13,
    35745968/10000000 ≤ removalPotential 9 (7/50) x +
      (7/4 * gap) * exteriorMoment (7/50) gap x := by
  have hd : ∀ᵐ x : Configuration 13, ∀ i j, i ≠ j → x i ≠ x j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr (configuration_pair_ne i j)
  filter_upwards [hd] with x hx
  obtain ⟨i,hi⟩ := minRadius_attained (n := 12) x
  let π := Equiv.swap 0 i
  have h0 : ‖(x ∘ π) 0‖ = minRadius x := by simp [π,hi]
  have hg := fluorine_empty_core_geometry (x ∘ π)
    (fun j k h => hx _ _ (π.injective.ne h)) (fun j => by rw [h0]; exact minRadius_le x (π j))
  rw [← removalPotential_eq_weightedRepulsion,removal_permute,h0] at hg
  refine hg.trans (add_le_add le_rfl ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change gap * _ - 1/2 ≤ _
  have he : gap * (1/(2*gap)) = 1/2 := by
    have := gap_pos
    field_simp
  rw [exteriorMoment,mul_sub,← mul_assoc,he,exteriorIndicator]
  split <;> norm_num

private theorem fluorine_integral {w : Configuration 13 → ℝ}
    (hw : Integrable w) (hn : ∀ x, 0 ≤ w x)
    (hv : Integrable (fun x => removalPotential 9 (7/50) x * w x))
    (hm : Integrable (fun x => exteriorMoment (7/50) gap x * w x)) :
    35745968/10000000 * (∫ x, w x) ≤ (∫ x, removalPotential 9 (7/50) x * w x) +
      (7/4 * gap) * ∫ x, exteriorMoment (7/50) gap x * w x := by
  rw [← integral_const_mul,← integral_const_mul,← integral_add hv (hm.const_mul _)]
  refine integral_mono_ae (hw.const_mul _) (hv.add (hm.const_mul _)) ?_
  filter_upwards [fluorine_geometry] with x hx
  simpa only [add_mul,mul_assoc] using mul_le_mul_of_nonneg_right hx (hn x)

private theorem fluorine_cut_geometry (F : fermionGraph 13) (k : ℕ) :
    35745968/10000000 * ‖fermionGraphValue 13 (cutState F k)‖^2 ≤
      weightedMass (cutState F k) (removalPotential 9 (7/50)) +
        (7/4 * gap) * weightedMass (cutState F k) (exteriorMoment (7/50) gap) := by
  have hm := minRadius_lipschitz (n := 12) |>.continuous.measurable
  have hmeas : Measurable (exteriorMoment (n := 12) (7/50) gap) :=
    (((measurable_const.max (hm.sub measurable_const)).pow_const 2).sub
      (measurable_const.mul (Measurable.ite (measurableSet_le measurable_const hm)
        measurable_const measurable_const)))
  have hlo (x : Configuration 13) : -(1/(2*gap)) ≤ exteriorMoment (7/50) gap x := by
    have hp := gap_pos
    have hc : 0 ≤ 1 / (2*gap) := by positivity
    unfold exteriorMoment exteriorIndicator
    split <;> linarith [sq_nonneg (max 0 (minRadius x - 7/50))]
  unfold weightedMass
  rw [← graph_mass_integral,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun s _ =>
    fluorine_integral (graph_sq_integrable (cutState F k) s) (fun _ => sq_nonneg _)
      (removalPotential_integrable 9 (7/50) k F s)
      (cut_moment_integrable (n := 12) (b := 7/50) (by norm_num) gap_pos F k _ hmeas
        hlo (fun _ => le_rfl) s)

noncomputable def fluorineMargin : ℝ :=
  occupationLower 13 (-49/125) [-1147/200,-141/125] [-419/1000] +
    35745968/10000000 - (7/50) * fluorineUpper

private theorem fluorine_cut_margin {e : ℝ} {F : fermionGraph 13}
    (hF : WeakEigen 9 e F) (he : e ≤ energy 9 12) (hU : e ≤ (fluorineUpper : ℝ)) (k : ℕ) :
    fluorineMargin * ‖fermionGraphValue 13 (cutState F k)‖^2 ≤
      (removalConstant (7/50) 13 + 7/8) * tailMass F k := by
  have hr := screened_weighted_removal (n := 12) (β := 7/50) (by norm_num) (by norm_num)
    hF he hU (S := fun _ => 0) continuous_const (B := 0) (by simp) k
  have ho := sp_channel_occupation_cutState (n := 12) (by norm_num) continuous_const
    fluorine_thirteen_occupation F k
  have hm := cut_exterior_moment (n := 12) hF hU
    (show (fluorineUpper : ℝ) + gap ≤ -111239/1400 by
      norm_num [fluorineUpper,gap,fluorineExteriorGap])
    real_fluorine_exterior_form_lower (by norm_num) gap_pos k
  have hm' := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 7/4 * gap from mul_nonneg (by norm_num) gap_pos.le)
  have coeff : 7/4 * gap * (1/(2*gap)) = 7/8 := by
    have := gap_pos
    field_simp
    norm_num
  rw [← mul_assoc,coeff] at hm'
  have hzero : screenedPotential (N := 13) 9 (7/50) (fun _ => 0) =
      removalPotential 9 (7/50) := by
    funext x
    simp [screenedPotential]
  simp only [Nat.reduceAdd,Nat.cast_ofNat,
    Rat.cast_div,Rat.cast_neg,Rat.cast_ofNat] at hr ho
  rw [hzero] at hr
  unfold fluorineMargin
  linarith only [hr,ho,hm',fluorine_cut_geometry F k]

private theorem fluorine_thirteen :
    E 9 13 = E 9 12 ∧ ¬ HasEigenLeThreshold 9 13 := by
  suffices h : ¬ HasEigenLeThreshold 9 13 from
    ⟨energy_eq_threshold_of_not_hasEigen (by decide) (by decide) h,h⟩
  intro h
  obtain ⟨e,he,F,hn,hF⟩ := normalized_threshold_eigenstate h
  change e ≤ E 9 12 at he
  have hU := he.trans (neutral_upper (by decide : 9 ≤ 12) real_fluorine_trial_upper)
  rw [E_eq_variational,Nat.cast_ofNat] at he
  rw [Nat.cast_ofNat] at hF
  have hlim := le_of_tendsto_of_tendsto ((cutState_mass_tendsto F hn).const_mul fluorineMargin)
    ((tailMass_tendsto_zero F).const_mul (removalConstant (7/50) 13 + 7/8))
    (Eventually.of_forall (fluorine_cut_margin hF he hU))
  norm_num [fluorineMargin,occupationLower,fluorineUpper] at hlim

theorem real_fluorine_ionization_bound_le_12 :
    ∀ N : ℕ, 13 ≤ N →
      AtomicIonization.RealHamiltonian.E 9 N = AtomicIonization.RealHamiltonian.E 9 (N - 1) ∧
      ¬ AtomicIonization.RealHamiltonian.HasEigenLeThreshold 9 N := by
  intro N hN
  rcases hN.eq_or_lt with rfl | h
  · exact fluorine_thirteen
  exact fluorine_ge_fourteen N h

end AtomicIonization.Unconditional
