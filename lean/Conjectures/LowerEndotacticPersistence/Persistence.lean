import Conjectures.LowerEndotacticPersistence.OneSidedBarrier

namespace LowerEndotacticPersistence

theorem persistent_trajectory_aux {d : ℕ} (hd : 0 < d) (N : RealReactionNetwork d)
    (hN : IsLowerEndotactic N) {kmin kmax : ℝ} {κ : ℝ → Reaction N → ℝ}
    (hκ : IsAdmissibleRateHistory N kmin kmax κ)
    {x₀ : Fin d → ℝ} {x : ℝ → Fin d → ℝ} (hx : IsCaratheodorySolution N κ x₀ x)
    {M : ℝ} (hM : ∀ t : ℝ, 0 ≤ t → ∀ i : Fin d, x t i ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → ∀ i : Fin d, ε ≤ x t i := by
  classical
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image x₀ Finset.univ_nonempty
  have hpos : 0 < x₀ i := hx.1 ▸ hx.2.1 0 le_rfl i
  have hu (j : Fin d) : x₀ j ≤ M := hx.1 ▸ hM 0 le_rfl j
  obtain ⟨ε, hε, hbound⟩ := uniform_persistence_of_lowerEndotactic_caratheodory_aux N hN
    hκ.1 hκ.2.1 (hpos.trans_le (hu i)) hpos
  exact ⟨ε, hε, hbound κ x₀ x hκ (fun j => ⟨hi j (Finset.mem_univ j), hu j⟩) hx hM⟩

/-- Classical mass-action systems with natural complexes inherit persistence
through the canonical real-complex embedding. -/
theorem bounded_persistent_of_lowerEndotactic_aux
    {d : ℕ} (hd : 0 < d) (N : GAC.Persistence.ReactionNetwork d)
    (hN : IsLowerEndotactic (ofNatNetwork N))
    (κ : GAC.Persistence.Reaction N → ℝ) (hκ : ∀ e, 0 < κ e)
    (x₀ : Fin d → ℝ) (x : ℝ → Fin d → ℝ)
    (hx : GAC.Persistence.IsGlobalForwardSolution N κ x₀ x)
    (hpos : ∀ t : ℝ, 0 ≤ t → GAC.Persistence.PositiveState (x t))
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ i : Fin d, x t i ≤ M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → ∀ i : Fin d, ε ≤ x t i := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨lo, hi, hbox⟩ := exists_admissibleRateHistory_const (ofNatNetwork N)
    (fun e => κ ((ofNatReactionEquiv N).symm e)) (fun e => hκ ((ofNatReactionEquiv N).symm e))
  exact persistent_trajectory_aux hd _ hN hbox (IsGlobalForwardSolution.toCaratheodory hx hpos) hM

end LowerEndotacticPersistence
