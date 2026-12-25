module

public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Angular
public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5RiccatiData
public import FormalChemResearch.UniversalIonization.LithiumDianion.Li5Model

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.LithiumDianion

theorem li5_margin_exact : (-57233/1000 : ℝ) + 77/2 - (5/2)*(-374851/50000) = 191/20000 := by
  norm_num

theorem li5_margin_pos : 0 < (-57233/1000 : ℝ) + 77/2 - (5/2)*(-374851/50000) := by
  rw [li5_margin_exact]
  norm_num

/-- Tree-free zero-box bound for lithium: `N_c(3) ≤ 5` (no 5-radius tree premise). -/
theorem lithium_ionization_bound_le_five (M : LithiumSpectralModel) :
    ∀ N : ℕ, 6 ≤ N → M.E N = M.E (N-1) ∧ ¬ M.HasEigenLeThreshold N :=
  fun N hN => lithium_nonbinding_ge_six M.toLiGe6Model N hN

/-- Conditional `N = 5` non-binding theorem (`Li²⁻`) given a tree accepted by the
    kernel-verified checker `checkLi5Tree`. The complete 107,964-leaf tree lives in
    `li5_geometry_final.json` and is replayed in exact rational arithmetic (pure stdlib
    `fractions.Fraction`) by `replay_li5_exact.py`; it is NOT expanded inside the Lean
    kernel, so `hTree` remains an explicit conditional premise here. -/
theorem lithium_nonbinding_five_of_tree_check (M : LithiumSpectralModel) (tree : Li5Tree)
    (hTree : checkLi5Tree tree = true) :
    M.E 5 = M.E 4 ∧ ¬ M.HasEigenLeThreshold 5 := by
  have hn : ¬ M.HasEigenLeThreshold 5 := by
    intro he
    have hU : ((-374851/50000 : ℚ):ℝ) = -374851/50000 := by norm_num
    have hG : ((77/2 : ℚ):ℝ) = 77/2 := by norm_num
    have impossible := M.weighted_removal (-374851/50000) (77/2)
      (-271/20) (-5053/500) (-173/20) (-9921/1000) (61803/100000)
      (by rw [hU]; exact M.li_anion_upper)
      (fun i => by rw [hU]; exact M.exterior_gap i)
      ⟨by norm_num, by simpa only [li5Theta, show (2*(1-1/2):ℚ)=1 by norm_num] using li5_effective_angular⟩
      (by norm_num) (by norm_num) (M.screened_sturm _ li5S0_valid)
      (M.screened_sturm _ li5S1_valid) (M.screened_sturm _ li5S2_valid)
      (M.screened_sturm _ li5P0_valid)
      (fun r hm h0 => by rw [hG]; exact (checkLi5Tree_sound tree hTree r hm h0).toAngular) he
    norm_num [li5Beta] at impossible
  exact ⟨le_antisymm (M.hvz_mono 5 (by decide))
    (le_of_not_gt fun h => hn (M.eigen_of_strict 5 (by decide) h)), hn⟩

/-- Conditional lithium dianion exclusion `N_c(3) ≤ 4` combining the tree-free `N ≥ 6`
    zero-box bound with `lithium_nonbinding_five_of_tree_check` under the explicit
    external tree-check premise `hTree : checkLi5Tree tree = true`. -/
theorem lithium_ionization_bound_le_four_of_tree_check (M : LithiumSpectralModel) (tree : Li5Tree)
    (hTree : checkLi5Tree tree = true) :
    ∀ N : ℕ, 5 ≤ N → M.E N = M.E (N-1) ∧ ¬ M.HasEigenLeThreshold N := by
  intro N hN
  rcases eq_or_lt_of_le hN with rfl|h
  · exact lithium_nonbinding_five_of_tree_check M tree hTree
  · exact lithium_ionization_bound_le_five M N (by omega)

end AtomicIonization.LithiumDianion
