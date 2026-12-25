module

public import FormalChemResearch.UniversalIonization.Spectral.Li5PureTree
public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Main

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional
open AtomicIonization.LithiumDianion

theorem li5_geometry_pure_kernel :
    ∀ r : Fin 5 → ℝ, Monotone r → (∀ i, 0 ≤ r i) →
      AtomicIonization.LithiumDianion.AngularFibreBound r (77 / 2) := by
  intro r hm h0
  by_cases h : r 4 ≤ 700
  · apply li5_pure_tree_root_ok r hm
    exact fun i => ⟨by simpa [Li5Box.root] using h0 i,
      by simpa [Li5Box.root] using (hm (show i ≤ 4 by omega)).trans h⟩
  · apply FibreBound.toAngular
    let f : BartaField := ⟨fun _ => 0, fun _ _ => 0, fun _ => 0⟩
    refine ⟨f, ?_, ?_⟩
    · intro i
      simp [f]
      positivity
    · intro x n hx hinj _ _
      subst r
      have tail := li5_geometry_tail x hm hinj (le_of_not_ge h)
      simpa [bartaPotential, f, BartaField.constant, BartaField.gamma, BartaField.K, li5Pairs]
        using tail.2.trans tail.1

theorem lithium_ionization_bound_le_four_pure_kernel
    (M : AtomicIonization.LithiumDianion.LithiumSpectralModel) :
    ∀ N : ℕ, 5 ≤ N →
      M.E N = M.E (N - 1) ∧ ¬ M.HasEigenLeThreshold N := by
  intro N hN
  rcases eq_or_lt_of_le hN with rfl | h
  · have hn : ¬ M.HasEigenLeThreshold 5 := by
      intro he
      have hU : ((-374851/50000 : ℚ):ℝ) = -374851/50000 := by norm_num
      have hG : ((77/2 : ℚ):ℝ) = 77/2 := by norm_num
      have impossible := M.weighted_removal (-374851/50000) (77/2)
        (-271/20) (-5053/500) (-173/20) (-9921/1000) (61803/100000)
        (by rw [hU]; exact M.li_anion_upper)
        (fun i => by rw [hU]; exact M.exterior_gap i)
        ⟨by norm_num, by simpa only [li5Theta, show (2*(1-1/2):ℚ)=1 by norm_num]
          using li5_effective_angular⟩
        (by norm_num) (by norm_num) (M.screened_sturm _ li5S0_valid)
        (M.screened_sturm _ li5S1_valid) (M.screened_sturm _ li5S2_valid)
        (M.screened_sturm _ li5P0_valid)
        (fun r hm h0 => by rw [hG]; exact li5_geometry_pure_kernel r hm h0) he
      norm_num [li5Beta] at impossible
    exact ⟨le_antisymm (M.hvz_mono 5 (by decide))
      (le_of_not_gt fun h => hn (M.eigen_of_strict 5 (by decide) h)), hn⟩
  · exact lithium_ionization_bound_le_five M N (by omega)

end AtomicIonization.Unconditional
