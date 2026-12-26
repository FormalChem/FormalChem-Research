module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJLocalRigidityAndVacancy.Part1

@[expose] public section




set_option autoImplicit false
set_option relaxedAutoImplicit false

open LJBochnerKernel LJ2DAnalyticBridgeAndUniqueness Filter Topology
open LJMod36PoissonDeriv (aStar)
open LJMod36Spectral (Node)


noncomputable section
namespace LJStage4

variable {N : ℕ}
open scoped Classical

theorem local_concentration (X : ∀ n : ℕ, Fin n → Point2) (hF : CleanEnergyFamily X)
    (R ε ρ : ℝ) (hε : 0 < ε) (hρ : 0 < ρ) (P : ∀ n, Fin n → Prop)
    (hgeom : ∀ η < ρ, ∀ n i, HasCollarBijection (X n) R ε i →
      ((∀ p, η ≤ |‖a2Pt p‖ - R|) → HasNonShellBijection (X n) R ε i) → P n i) :
    Tendsto (fun n => (((Finset.univ : Finset (Fin n)).filter (P n)).card : ℝ) / (n : ℝ))
      atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun τ hτ => ?_
  let gap := min (1 / 5) (vacancyFloor R)
  have hg : 0 < gap := lt_min (by norm_num) (vacancyFloor_pos R)
  obtain ⟨r, η, hr, hR, hη, hsmall, htail, hmove⟩ :=
    choose_errors R (min ε ρ) gap τ hF.C_far (lt_min hε hρ) hg hτ
  have hηε := (lt_min_iff.mp (lt_min_iff.mp hsmall).1).1
  have hηρ := (lt_min_iff.mp (lt_min_iff.mp hsmall).1).2
  obtain ⟨δ, hd, hδ, hsnap⟩ := near_equilateral_compactness_snap r η hr hη
  obtain ⟨rhs, ht, havg⟩ := hF.avg_excess_tendsto r δ hr hd hδ
  have hfew := hF.G_compl_tendsto r δ hr hd hδ
  filter_upwards [eventually_ge_atTop 1,
    ht.eventually (gt_mem_nhds (show 0 < τ * gap / 8 by positivity)),
    hfew.eventually (gt_mem_nhds (half_pos hτ))] with n hn hsum hf
  have he := excess_estimates X hF R ε gap τ r η δ rfl hg hτ hr hR hη hηε hd hδ
    htail hmove hsnap (P n) (hgeom η hηρ n)
  refine markov_split (hF.C r δ n) (hF.G r δ n) _
    (fun i => (∑ j ∈ (hF.C r δ n).erase i, ljPotential ‖X n i - X n j‖) -
      2 * e_tri Z_A2_6 Z_A2_12) hn (hF.G_subset_C r δ n) hg hτ (fun i hi => (he i hi).1)
    ?_ ((havg n hn).trans_lt hsum) hf
  intro i hi hbad
  exact (he i (hF.G_subset_C r δ n hi)).2 hi
    (fun hp => hbad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))

/-- Theorem 4.2(b), with the geometric event fixed independently of the energy tolerances. -/
theorem local_crystallization_collar_of_clean_family
    (X : ∀ N : ℕ, Fin N → Point2) (hF : CleanEnergyFamily X)
    (R : ℝ) (_hR : 0 < R) (ε : ℝ) (hε : 0 < ε) (hε' : ε < aStar / 4) :
    Tendsto (fun N => (((Finset.univ : Finset (Fin N)).filter
      (fun i => HasCollarBijection (X N) R ε i)).card : ℝ) / (N : ℝ)) atTop (nhds 1) :=
  local_concentration X hF R ε (aStar / 4) hε (hε.trans hε')
    (fun N => HasCollarBijection (X N) R ε) (fun _ _ _ _ h _ => h)

theorem nonshell_clearance (R : ℝ) (hns : ∀ p : ℤ × ℤ, ‖a2Pt p‖ ≠ R) :
    ∃ ρ > 0, ∀ p, ρ ≤ |‖a2Pt p‖ - R| := by
  have hsmall : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ p : a2BallFinset (R + 1), ρ ≤ |‖a2Pt p.val‖ - R| :=
    eventually_all.mpr fun p =>
      (eventually_le_nhds (abs_pos.mpr (sub_ne_zero.mpr (hns p.val)))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨ρ, hl, hp, hu⟩ := (hsmall.and
    ((show ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ from self_mem_nhdsWithin).and
      ((eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨ρ, hp, fun p => ?_⟩
  by_cases h : ‖a2Pt p‖ ≤ R + 1
  · exact hl ⟨p, mem_a2BallFinset.mpr h⟩
  exact le_trans (by linarith : ρ ≤ ‖a2Pt p‖ - R) (le_abs_self _)

/-- Theorem 4.2(a). A positive distance to the lattice shells fixes the exact closed ball. -/
theorem local_crystallization_nonshell_of_clean_family
    (X : ∀ N : ℕ, Fin N → Point2) (hF : CleanEnergyFamily X) (R : ℝ) (_hR : 0 < R)
    (hns : ∀ p : ℤ × ℤ, ‖a2Pt p‖ ≠ R) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N => (((Finset.univ : Finset (Fin N)).filter
      (fun i => HasNonShellBijection (X N) R ε i)).card : ℝ) / (N : ℝ)) atTop (nhds 1) := by
  obtain ⟨ρ, hρ, hclear⟩ := nonshell_clearance R hns
  exact local_concentration X hF R ε ρ hε hρ (fun N => HasNonShellBijection (X N) R ε)
    (fun _ h _ _ _ hs => hs (fun p => h.le.trans (hclear p)))

end LJStage4
end
