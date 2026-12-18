import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.SecondPeriod.SpectralFramework
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.SecondPeriod.RiccatiDataBC
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.SecondPeriod.RiccatiDataNO
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.SecondPeriod.RiccatiDataFNe

namespace W4Ionization.SecondPeriod

open HomogeneousFamily SlaterTrials RiccatiData

private theorem energy_le_trial_upper {Z : ℕ} (M : AtomicSpectralModelZ Z)
    (hZ : 5 ≤ Z) (hZ' : Z ≤ 10) (trial : Trial) (U : ℚ)
    (hs1 : 0 < trial.s1) (hs2 : 0 < trial.s2) (hp : 0 < trial.p)
    (hU : trial.energy Z ≤ U) (N : ℕ) (hN : Z+1 ≤ N) :
    M.E (N-1) ≤ U :=
  (energy_le_neutral M (by omega) (N-1) (by omega)).trans
    ((M.rayleigh_ritz_1s2_2s2_2p trial hZ hZ' hs1 hs2 hp).trans (by exact_mod_cast hU))

private theorem constant_screen_nonbinding {Z : ℕ} (M : AtomicSpectralModelZ Z)
    (hZ : 5 ≤ Z) (hZ' : Z ≤ 10) (N₀ : ℕ) (hN0 : Z+1 ≤ N₀)
    (trial : Trial) (beta U floor : ℚ) (s p : List ℚ) (g : ℝ)
    (hs1 : 0 < trial.s1) (hs2 : 0 < trial.s2) (hp : 0 < trial.p)
    (hU : trial.energy Z ≤ U) (hBeta : 0 < beta)
    (hOccupation : OccupationBounds M.radialNegIndex beta floor s p)
    (hGeom : ∀ N : ℕ, N₀ ≤ N → ∀ x : Fin N → Space,
      (∀ i j, i ≠ j → x i ≠ x j) → (N:ℝ)*g ≤ weightedRepulsion beta x-Z*radiusSum x)
    (hSlope : 0 ≤ (floor:ℝ)+g)
    (hMargin : 0 < occupationLower N₀ floor s p+(N₀:ℝ)*g-(beta:ℝ)*U) :
    ∀ N : ℕ, N₀ ≤ N → M.E N = M.E (N-1) ∧ ¬ M.HasEigenLeThreshold N := by
  intro N hN
  apply M.quadratic_removal_constant_screen N beta U floor s p g (by omega) hBeta
    (energy_le_trial_upper M hZ hZ' trial U hs1 hs2 hp hU N (by omega))
    hOccupation (hGeom N hN)
  have hReal : (N₀:ℝ) ≤ N := by exact_mod_cast hN
  have h := mul_nonneg (sub_nonneg.mpr hReal) hSlope
  unfold occupationLower at *
  nlinarith only [h, hMargin]


private theorem boron_occupation (M : AtomicSpectralModelZ 5) :
    OccupationBounds M.radialNegIndex (1 / 2) (-43 / 100) [(-159 / 25), (-32 / 25)] [(-59 / 100)] := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, by decide +kernel, by decide +kernel⟩
    · intro entry h
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.mem_nil_iff,
        or_false] at h
      rcases h with rfl | rfl
      · exact certified_radial_index M certBS0_valid
      · exact certified_radial_index M certBS1_valid
    · exact certified_radial_index M certBS2_valid
  · refine ⟨?_, ?_, by decide +kernel, by decide +kernel⟩
    · intro entry h
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_singleton] at h
      subst entry
      exact certified_radial_index M certBP0_valid
    · exact certified_radial_index M certBP1_valid
  · intro ell hell
    exact radial_tail_of_certificate M certBD0_valid rfl ell (by change 2 ≤ ell; omega)


theorem boron_nonbinding_ge_9 (M : AtomicSpectralModelZ 5) :
    ∀ N : ℕ, 9 ≤ N → M.E N = M.E (N-1) ∧ ¬ M.HasEigenLeThreshold N := by
  refine constant_screen_nonbinding M (by decide +kernel) (by decide +kernel) 9 (by decide +kernel)
    boronTrial (1 / 2) boronUpper (-43 / 100) [(-159 / 25), (-32 / 25)] [(-59 / 100)] (83/50)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) boron_trial_upper (by decide +kernel)
    (boron_occupation M) ?_ (by norm_num) ?_
  · intro N hN x hdist
    have h := boron_constant_screen N hN x hdist
    norm_num at h ⊢
    exact h
  · norm_num [occupationLower, boronUpper]

private theorem carbon_occupation (M : AtomicSpectralModelZ 6) :
    OccupationBounds M.radialNegIndex (7 / 20) (-43 / 100) [(-641 / 100), (-129 / 100)] [(-3 / 5)] := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, by decide +kernel, by decide +kernel⟩
    · intro entry h
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.mem_nil_iff,
        or_false] at h
      rcases h with rfl | rfl
      · exact certified_radial_index M certCS0_valid
      · exact certified_radial_index M certCS1_valid
    · exact certified_radial_index M certCS2_valid
  · refine ⟨?_, ?_, by decide +kernel, by decide +kernel⟩
    · intro entry h
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_singleton] at h
      subst entry
      exact certified_radial_index M certCP0_valid
    · exact certified_radial_index M certCP1_valid
  · intro ell hell
    exact radial_tail_of_certificate M certCD0_valid rfl ell (by change 2 ≤ ell; omega)


theorem carbon_nonbinding_ge_10 (M : AtomicSpectralModelZ 6) :
    ∀ N : ℕ, 10 ≤ N → M.E N = M.E (N-1) ∧ ¬ M.HasEigenLeThreshold N := by
  refine constant_screen_nonbinding M (by decide +kernel) (by decide +kernel) 10 (by decide +kernel)
    carbonTrial (7 / 20) carbonUpper (-43 / 100) [(-641 / 100), (-129 / 100)] [(-3 / 5)] (123/100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) carbon_trial_upper (by decide +kernel)
    (carbon_occupation M) ?_ (by norm_num) ?_
  · intro N hN x hdist
    have h := carbon_constant_screen N hN x hdist
    norm_num at h ⊢
    exact h
  · norm_num [occupationLower, carbonUpper]

private theorem nitrogen_occupation (M : AtomicSpectralModelZ 7) :
    OccupationBounds M.radialNegIndex (1 / 4) (-43 / 100) [(-156 / 25), (-63 / 50)] [(-14 / 25)] := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, by decide +kernel, by decide +kernel⟩
    · intro entry h
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.mem_nil_iff,
        or_false] at h
      rcases h with rfl | rfl
      · exact certified_radial_index M certNS0_valid
      · exact certified_radial_index M certNS1_valid
    · exact certified_radial_index M certNS2_valid
  · refine ⟨?_, ?_, by decide +kernel, by decide +kernel⟩
    · intro entry h
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_singleton] at h
      subst entry
      exact certified_radial_index M certNP0_valid
    · exact certified_radial_index M certNP1_valid
  · intro ell hell
    exact radial_tail_of_certificate M certND0_valid rfl ell (by change 2 ≤ ell; omega)


theorem nitrogen_nonbinding_ge_11 (M : AtomicSpectralModelZ 7) :
    ∀ N : ℕ, 11 ≤ N → M.E N = M.E (N-1) ∧ ¬ M.HasEigenLeThreshold N := by
  refine constant_screen_nonbinding M (by decide +kernel) (by decide +kernel) 11 (by decide +kernel)
    nitrogenTrial (1 / 4) nitrogenUpper (-43 / 100) [(-156 / 25), (-63 / 50)] [(-14 / 25)] (41/50)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) nitrogen_trial_upper (by decide +kernel)
    (nitrogen_occupation M) ?_ (by norm_num) ?_
  · intro N hN x hdist
    have h := nitrogen_constant_screen N hN x hdist
    norm_num at h ⊢
    exact h
  · norm_num [occupationLower, nitrogenUpper]

private theorem oxygen_occupation (M : AtomicSpectralModelZ 8) :
    OccupationBounds M.radialNegIndex (3 / 20) (-2 / 5) [(-123 / 25), (-49 / 50)] [] := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, by decide +kernel, by decide +kernel⟩
    · intro entry h
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.mem_nil_iff,
        or_false] at h
      rcases h with rfl | rfl
      · exact certified_radial_index M certOS0_valid
      · exact certified_radial_index M certOS1_valid
    · exact certified_radial_index M certOS2_valid
  · refine ⟨?_, ?_, by decide +kernel, by decide +kernel⟩
    · intro entry h
      simp at h
    · exact certified_radial_index M certOP0_valid
  · intro ell hell
    exact radial_tail_of_certificate M certOP0_valid rfl ell (by change 1 ≤ ell; omega)


theorem oxygen_nonbinding_ge_12 (M : AtomicSpectralModelZ 8) :
    ∀ N : ℕ, 12 ≤ N → M.E N = M.E (N-1) ∧ ¬ M.HasEigenLeThreshold N := by
  refine constant_screen_nonbinding M (by decide +kernel) (by decide +kernel) 12 (by decide +kernel)
    oxygenTrial (3 / 20) oxygenUpper (-2 / 5) [(-123 / 25), (-49 / 50)] [] (53/100)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) oxygen_trial_upper (by decide +kernel)
    (oxygen_occupation M) ?_ (by norm_num) ?_
  · intro N hN x hdist
    have h := oxygen_constant_screen N hN x hdist
    norm_num at h ⊢
    exact h
  · norm_num [occupationLower, oxygenUpper]

private theorem fluorine_thirteen_occupation (M : AtomicSpectralModelZ 9) :
    OccupationBounds M.radialNegIndex (7 / 50) (-49 / 125) [(-1147 / 200), (-141 / 125)] [(-419 / 1000)] := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, by decide +kernel, by decide +kernel⟩
    · intro entry h
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.mem_nil_iff,
        or_false] at h
      rcases h with rfl | rfl
      · exact certified_radial_index M certF13S0_valid
      · exact certified_radial_index M certF13S1_valid
    · exact certified_radial_index M certF13S2_valid
  · refine ⟨?_, ?_, by decide +kernel, by decide +kernel⟩
    · intro entry h
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_singleton] at h
      subst entry
      exact certified_radial_index M certF13P0_valid
    · exact certified_radial_index M certF13P1_valid
  · intro ell hell
    exact radial_tail_of_certificate M certF13D0_valid rfl ell (by change 2 ≤ ell; omega)

private theorem fluorine_occupation (M : AtomicSpectralModelZ 9) :
    OccupationBounds M.radialNegIndex (4 / 25) (-7 / 10) [(-137 / 20), (-3 / 2)] [] := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, by decide +kernel, by decide +kernel⟩
    · intro entry h
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.mem_nil_iff,
        or_false] at h
      rcases h with rfl | rfl
      · exact certified_radial_index M certFS0_valid
      · exact certified_radial_index M certFS1_valid
    · exact certified_radial_index M certFS2_valid
  · refine ⟨?_, ?_, by decide +kernel, by decide +kernel⟩
    · intro entry h
      simp at h
    · exact certified_radial_index M certFP0_valid
  · intro ell hell
    exact radial_tail_of_certificate M certFD0_valid rfl ell (by change 2 ≤ ell; omega)


theorem fluorine_nonbinding_ge_14 (M : AtomicSpectralModelZ 9) :
    ∀ N : ℕ, 14 ≤ N → M.E N = M.E (N-1) ∧ ¬ M.HasEigenLeThreshold N := by
  refine constant_screen_nonbinding M (by decide +kernel) (by decide +kernel) 14 (by decide +kernel)
    fluorineTrial (4 / 25) fluorineUpper (-7 / 10) [(-137 / 20), (-3 / 2)] [] (29/25)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) fluorine_trial_upper (by decide +kernel)
    (fluorine_occupation M) ?_ (by norm_num) ?_
  · intro N hN x hdist
    have h := fluorine_constant_screen N hN x hdist
    norm_num at h ⊢
    exact h
  · norm_num [occupationLower, fluorineUpper]

private theorem neon_occupation (M : AtomicSpectralModelZ 10) :
    OccupationBounds M.radialNegIndex (3 / 25) (-3 / 5) [(-127 / 20), (-7 / 5)] [] := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, by decide +kernel, by decide +kernel⟩
    · intro entry h
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.mem_nil_iff,
        or_false] at h
      rcases h with rfl | rfl
      · exact certified_radial_index M certNeS0_valid
      · exact certified_radial_index M certNeS1_valid
    · exact certified_radial_index M certNeS2_valid
  · refine ⟨?_, ?_, by decide +kernel, by decide +kernel⟩
    · intro entry h
      simp at h
    · exact certified_radial_index M certNeP0_valid
  · intro ell hell
    exact radial_tail_of_certificate M certNeD0_valid rfl ell (by change 2 ≤ ell; omega)


theorem neon_nonbinding_ge_15 (M : AtomicSpectralModelZ 10) :
    ∀ N : ℕ, 15 ≤ N → M.E N = M.E (N-1) ∧ ¬ M.HasEigenLeThreshold N := by
  refine constant_screen_nonbinding M (by decide +kernel) (by decide +kernel) 15 (by decide +kernel)
    neonTrial (3 / 25) neonUpper (-3 / 5) [(-127 / 20), (-7 / 5)] [] (17/20)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) neon_trial_upper (by decide +kernel)
    (neon_occupation M) ?_ (by norm_num) ?_
  · intro N hN x hdist
    have h := neon_constant_screen N hN x hdist
    norm_num at h ⊢
    exact h
  · norm_num [occupationLower, neonUpper]


theorem fluorine_nonbinding_thirteen (M : AtomicSpectralModelZ 9) :
    M.E 13 = M.E 12 ∧ ¬ M.HasEigenLeThreshold 13 := by
  have hE := energy_le_trial_upper M (by decide +kernel) (by decide +kernel) fluorineTrial fluorineUpper
    (by decide +kernel) (by decide +kernel) (by decide +kernel) fluorine_trial_upper 13 (by decide +kernel)
  refine M.quadratic_removal_empty_core_moment 13 (7/50) fluorineUpper (-49/125)
    [-1147/200, -141/125] [-419/1000] (7/50) fluorineExteriorGap (7/4) 5 (14/25)
    (35745968/10000000) (by decide +kernel) (by decide +kernel) hE (by norm_num)
    (by norm_num [fluorineExteriorGap]) (by norm_num) (by norm_num) (by norm_num)
    ?_ (fluorine_thirteen_occupation M) ?_ ?_
  · have h := fluorine_exterior_lower M rfl
    norm_num [fluorineUpper, fluorineExteriorGap]
    linarith
  · intro x hdist hOrder
    have h := fluorine_empty_core_geometry x hdist hOrder
    norm_num at h ⊢
    exact h
  · norm_num [occupationLower, fluorineUpper]

theorem fluorine_nonbinding_ge_thirteen (M : AtomicSpectralModelZ 9) :
    ∀ N : ℕ, 13 ≤ N → M.E N = M.E (N-1) ∧ ¬ M.HasEigenLeThreshold N := by
  intro N hN
  by_cases h : N = 13
  · subst N
    exact fluorine_nonbinding_thirteen M
  · exact fluorine_nonbinding_ge_14 M N (by omega)

private theorem ionization_bound_of_nonbinding {Z bound : ℕ} (M : AtomicSpectralModelZ Z)
    (h : ∀ N : ℕ, bound+1 ≤ N → M.E N = M.E (N-1) ∧ ¬ M.HasEigenLeThreshold N) :
    ∀ N : ℕ, M.E N < M.E (N-1) → N ≤ bound := by
  intro N hBinding
  by_contra! hN
  exact hBinding.ne (h N (by omega)).1


theorem boron_ionization_bound_le_8 (M : AtomicSpectralModelZ 5) :
    ∀ N : ℕ, M.E N < M.E (N-1) → N ≤ 8 :=
  ionization_bound_of_nonbinding M (boron_nonbinding_ge_9 M)


theorem carbon_ionization_bound_le_9 (M : AtomicSpectralModelZ 6) :
    ∀ N : ℕ, M.E N < M.E (N-1) → N ≤ 9 :=
  ionization_bound_of_nonbinding M (carbon_nonbinding_ge_10 M)


theorem nitrogen_ionization_bound_le_10 (M : AtomicSpectralModelZ 7) :
    ∀ N : ℕ, M.E N < M.E (N-1) → N ≤ 10 :=
  ionization_bound_of_nonbinding M (nitrogen_nonbinding_ge_11 M)


theorem oxygen_ionization_bound_le_11 (M : AtomicSpectralModelZ 8) :
    ∀ N : ℕ, M.E N < M.E (N-1) → N ≤ 11 :=
  ionization_bound_of_nonbinding M (oxygen_nonbinding_ge_12 M)


theorem fluorine_ionization_bound_le_12 (M : AtomicSpectralModelZ 9) :
    ∀ N : ℕ, M.E N < M.E (N-1) → N ≤ 12 :=
  ionization_bound_of_nonbinding M (fluorine_nonbinding_ge_thirteen M)


theorem neon_ionization_bound_le_14 (M : AtomicSpectralModelZ 10) :
    ∀ N : ℕ, M.E N < M.E (N-1) → N ≤ 14 :=
  ionization_bound_of_nonbinding M (neon_nonbinding_ge_15 M)


end W4Ionization.SecondPeriod
