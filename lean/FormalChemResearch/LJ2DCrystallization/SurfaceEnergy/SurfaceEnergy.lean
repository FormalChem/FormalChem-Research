module

public import FormalChemResearch.LJ2DCrystallization.SurfaceEnergy.LatticeCut
public import FormalChemResearch.LJ2DCrystallization.SurfaceEnergy.RotatedProjections

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open LJBochnerKernel LJ2DAnalyticBridgeAndUniqueness LJStage4
open LJMod36PoissonDeriv (aStar)
open LJEwaldConstants LJKernelIV

namespace LJStage5

theorem nearest_surface_lower (T : Finset Site) (hT : T.Nonempty) :
    1 / 2 * |ljPotential aStar| * (4 * Real.sqrt 3 * Real.sqrt T.card - 1) ≤
      ljEnergy (patch T) - T.card * e_tri Z_A2_6 Z_A2_12 := by
  rw [lj2d_exact_a2_patch_cut]
  exact (mul_le_mul_of_nonneg_left (a2_isoperimetric T hT) (by positivity)).trans
    (nearest_cut_lower T)

theorem nearest_bond_bounds :
    996289772 / 1000000000 ≤ |ljPotential aStar| ∧ |ljPotential aStar| ≤ 1 := by
  have hlo : 99019363628 / 100000000000 ≤ aStar :=
    le_trans (by norm_num [aStarBox, scale]) (RI.lower_le aStarBox_mem)
  have hhi : aStar ≤ 1 := (RI.le_upper aStarBox_mem).trans (by norm_num [aStarBox, scale])
  have ha : 0 < aStar := a_star_pos
  have hneg : ljPotential aStar < 0 := by
    rw [← (mem_directions_iff (1, 0)).mp (by decide)]
    exact a2Pt_potential_neg (by decide)
  rw [abs_of_neg hneg]
  refine ⟨?_, neg_le.mpr (ljPotential_ge_neg_one _)⟩
  have h₁ : 1 ≤ aStar⁻¹ ^ 6 := one_le_pow₀ (one_le_inv₀ ha |>.mpr hhi)
  have h₂ : aStar⁻¹ ^ 6 ≤ 10609116405 / 10000000000 := by
    exact (pow_le_pow_left₀ (by positivity) (inv_anti₀
      (by norm_num : (0 : ℝ) < 99019363628 / 100000000000) hlo) 6).trans (by norm_num)
  unfold ljPotential
  nlinarith only [sq_le_sq₀ (sub_nonneg.mpr h₁)
    (by norm_num : (0 : ℝ) ≤ 10609116405 / 10000000000 - 1) |>.mpr (sub_le_sub_right h₂ 1)]

theorem nearest_surface_rational (T : Finset Site) (hT : T.Nonempty) :
    3451249 / 1000000 * Real.sqrt T.card - 1 / 2 ≤
      ljEnergy (patch T) - T.card * e_tri Z_A2_6 Z_A2_12 := by
  have hs : 17320508075 / 10000000000 ≤ Real.sqrt 3 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hc := mul_le_mul nearest_bond_bounds.1 hs (by norm_num) (abs_nonneg _)
  have hc' := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg T.card)
  linarith only [nearest_surface_lower T hT, nearest_bond_bounds.2, hc', Real.sqrt_nonneg T.card]

theorem bond_turn (d : Site) : bond (turn d) = bond d := by
  have hn (p : Site) : ‖a2Pt p‖ ^ 2 = (a2QuadForm p.1 p.2 : ℝ) * aStar ^ 2 :=
    a2Pt_norm_sq _ _
  have he : ‖a2Pt (turn d)‖ = ‖a2Pt d‖ := by
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (show (2 : ℕ) ≠ 0 by decide),
      hn, hn, turn_quad]
  rw [bond, bond, he]

/-- Each orientation occurs three times in the sum over rotated triples. -/
theorem triple_hasSum (T : Finset Site) :
    HasSum (fun d => (threeExits T d : ℝ) * bond d) (6 * cut T) := by
  have h := crossing_hasSum T
  have ht := turn.hasSum_iff.mpr h
  have hh := turn.hasSum_iff.mpr ht
  rw [show 6 * cut T = 2 * cut T + 2 * cut T + 2 * cut T by ring]
  apply ((h.add ht).add hh).congr_fun
  intro d
  simp only [Function.comp_apply, crossing, threeExits, Nat.cast_add, bond_turn, add_mul]

/-- Apply the same estimate to every rotated triple, including distant shells. -/
theorem all_shell_lower (T : Finset Site) (c : ℝ)
    (hc : ∀ d : Site, d ≠ 0 → c ≤ threeExits T d) :
    -e_tri Z_A2_6 Z_A2_12 / 3 * c ≤ ljEnergy (patch T) - T.card * e_tri Z_A2_6 Z_A2_12 := by
  rw [lj2d_exact_a2_patch_cut]
  have h := bond_hasSum.mul_left c
  have ht := triple_hasSum T
  have he := h.summable.tsum_le_tsum (fun d => by
    by_cases hd : d = 0
    · simp [hd]
    exact mul_le_mul_of_nonneg_right (hc d hd) (bond_nonneg d)) ht.summable
  rw [h.tsum_eq, ht.tsum_eq] at he
  linarith only [he]

theorem all_shell_sqrt_lower (T : Finset Site) :
    -e_tri Z_A2_6 Z_A2_12 / 3 * Real.sqrt (12 * T.card - 3) ≤
      ljEnergy (patch T) - T.card * e_tri Z_A2_6 Z_A2_12 := by
  apply all_shell_lower
  intro d hd
  rw [Real.sqrt_le_left (by positivity), sub_le_iff_le_add]
  exact_mod_cast threeExits_sq T hd

theorem all_shell_pure_lower (T : Finset Site) (hT : 2 ≤ T.card) :
    -e_tri Z_A2_6 Z_A2_12 / 3 * Real.sqrt (81 * T.card / 7) ≤
      ljEnergy (patch T) - T.card * e_tri Z_A2_6 Z_A2_12 := by
  apply all_shell_lower
  intro d hd
  rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by norm_num), mul_comm _ (7 : ℝ)]
  exact_mod_cast threeExits_pure T hT hd

theorem bulk_lower :
    3382123478611066 / 1000000000000000 ≤ -e_tri Z_A2_6 Z_A2_12 := by
  rw [le_neg]
  exact (RI.le_upper eTriBox_mem).trans (by norm_num [eTriBox, scale])

theorem lj2d_exact_a2_patch_surface_energy_lower (T : Finset Site) (hT : T.Nonempty) :
    39053398016173 / 10000000000000 * Real.sqrt T.card - 52322 / 100000 ≤
      ljEnergy (patch T) - T.card * e_tri Z_A2_6 Z_A2_12 := by
  refine le_trans ?_ (all_shell_sqrt_lower T)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right bulk_lower
    (by norm_num : (0 : ℝ) ≤ 3)) (Real.sqrt_nonneg _))
  have hn : (1 : ℝ) ≤ T.card := by exact_mod_cast Finset.card_pos.mpr hT
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 12 * T.card - 3)]
  linarith only [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) T.card), hn, Real.one_le_sqrt.mpr hn]

theorem lj2d_exact_a2_patch_pure_sqrt_lower (T : Finset Site) (hT : 2 ≤ T.card) :
    3834967554736 / 1000000000000 * Real.sqrt T.card ≤
      ljEnergy (patch T) - T.card * e_tri Z_A2_6 Z_A2_12 := by
  refine le_trans ?_ (all_shell_pure_lower T hT)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right bulk_lower
    (by norm_num : (0 : ℝ) ≤ 3)) (Real.sqrt_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith only [Nat.cast_nonneg (α := ℝ) T.card]

theorem lj2d_lattice_sites_surface_energy_lower {N : ℕ} (X : Fin N → Point2)
    (hi : Function.Injective X) (hX : ∀ i, X i ∈ a2Set aStar) (hN : 1 ≤ N) :
    39053398016173 / 10000000000000 * Real.sqrt N - 52322 / 100000 ≤
      ljEnergy X - N * e_tri Z_A2_6 Z_A2_12 ∧
    (2 ≤ N → 3834967554736 / 1000000000000 * Real.sqrt N ≤
      ljEnergy X - N * e_tri Z_A2_6 Z_A2_12) := by
  obtain ⟨T, ht, he⟩ := energy_of_lattice_sites X hi hX
  rw [he, ← ht]
  exact ⟨lj2d_exact_a2_patch_surface_energy_lower T (Finset.card_pos.mp (by omega)),
    lj2d_exact_a2_patch_pure_sqrt_lower T⟩

end LJStage5
