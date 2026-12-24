import Conjectures.LowerEndotacticPersistence.LowerEndotactic

namespace LowerEndotacticPersistence

open GAC.Persistence (massAction monomial dot HasReaction WeaklyReversible IsGlobalForwardSolution
  PositiveState)

noncomputable section

private abbrev Complex2 := Fin 2 → ℕ

/-- The reactions in order, with species coordinates X, Y. -/
private def edge : Fin 3 → Complex2 × Complex2 :=
  ![(![0, 0], ![1, 0]), (![0, 0], ![0, 1]), (![1, 1], ![0, 1])]

private def edgeEmbedding : Fin 3 ↪ Complex2 × Complex2 :=
  ⟨edge, by decide +revert⟩

def escape2DNatNetwork : GAC.Persistence.ReactionNetwork 2 where
  reactions := Finset.univ.map edgeEmbedding
  complexes := Finset.univ.image (fun k => (edge k).1) ∪ Finset.univ.image (fun k => (edge k).2)
  source_mem := by
    rintro _ he
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp he
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  target_mem := by
    rintro _ he
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp he
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  source_ne_target := by
    rintro _ he
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp he
    exact (show ∀ i, (edge i).1 ≠ (edge i).2 by decide) k

def escape2DNetwork := ofNatNetwork escape2DNatNetwork

private def indexedReaction (k : Fin 3) : GAC.Persistence.Reaction escape2DNatNetwork :=
  ⟨edge k, Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩⟩

private def reactionEquiv : Fin 3 ≃ GAC.Persistence.Reaction escape2DNatNetwork :=
  Equiv.ofBijective indexedReaction
    ⟨fun _ _ h => edgeEmbedding.injective (congrArg Subtype.val h), by
      rintro ⟨e, he⟩
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp he
      exact ⟨k, rfl⟩⟩

private def realReactionEquiv : Fin 3 ≃ Reaction escape2DNetwork :=
  reactionEquiv.trans (ofNatReactionEquiv escape2DNatNetwork)

theorem escape2D_massAction (x : Fin 2 → ℝ) :
    massAction escape2DNatNetwork (fun _ => 1) x = ![1 - x 0 * x 1, 1] := by
  funext i
  unfold massAction
  rw [← reactionEquiv.sum_comp]
  change (∑ k : Fin 3, 1 * monomial x (edge k).1 *
    (((edge k).2 i : ℝ) - ((edge k).1 i : ℝ))) = _
  fin_cases i <;> norm_num [Fin.sum_univ_succ, Fin.prod_univ_succ, edge, monomial,
    Matrix.cons_val]; ring

theorem escape2D_isLowerEndotactic : IsLowerEndotactic escape2DNetwork := by
  apply isLowerEndotactic_iff_witness.mpr
  intro r hr e he
  obtain ⟨k, rfl⟩ := realReactionEquiv.surjective e
  have drift (j : Fin 3) : dot r (rxnVec (realReactionEquiv j)) = ![r 0, r 1, -r 0] j := by
    change (∑ i, r i * (((edge j).2 i : ℝ) - ((edge j).1 i : ℝ))) = _
    fin_cases j <;> norm_num [Fin.sum_univ_succ, edge, Matrix.cons_val]
  rw [drift] at he
  refine ⟨realReactionEquiv 0, ?_, ?_⟩
  · rw [drift]
    fin_cases k <;> norm_num [Matrix.cons_val] at he ⊢ <;> linarith [hr 0, hr 1]
  · change (∑ i, r i * ((edge 0).1 i : ℝ)) < ∑ i, r i * ((edge k).1 i : ℝ)
    fin_cases k <;> norm_num [Fin.sum_univ_succ, edge, Matrix.cons_val] at he ⊢ <;>
      linarith [hr 0, hr 1]

open Filter Set Topology

theorem escape2D_global :
    ∃ u : ℝ → Fin 2 → ℝ, IsGlobalForwardSolution escape2DNatNetwork (fun _ => 1)
      ![1/2, 2] u ∧ (∀ t ≥ 0, PositiveState (u t) ∧ u t 0 ≤ 1/2 ∧ u t 1 = 2 + t) ∧
      Tendsto (fun t => u t 0) atTop (𝓝 0) ∧ Tendsto (fun t => u t 1) atTop atTop := by
  let E := fun t : ℝ => Real.exp (2*t + t^2/2)
  let A := fun t : ℝ => (1:ℝ)/2 + ∫ s in (0:ℝ)..t, E s
  let x := fun t => A t / E t
  have ep (t) : 0 < E t := Real.exp_pos _
  have ec : Continuous E := by unfold E; fun_prop
  have de (t) : HasDerivAt E (E t * (2+t)) t := by
    unfold E
    convert (((hasDerivAt_id' t).const_mul 2).add
      (((hasDerivAt_id' t).pow 2).div_const 2)).exp using 1; norm_num
  have da (t) : HasDerivAt A (E t) t :=
    (intervalIntegral.integral_hasDerivAt_right (ec.intervalIntegrable 0 t)
      (ec.stronglyMeasurableAtFilter _ _) ec.continuousAt).const_add _
  have dx (t) : HasDerivAt x (1 - x t * (2+t)) t := by
    convert (da t).div (de t) (ep t).ne' using 1
    unfold x
    field_simp [(ep t).ne']
  have x0 : x 0 = 1/2 := by simp [x,A,E]
  have xp (t : ℝ) (ht : 0 ≤ t) : 0 < x t :=
    div_pos (add_pos_of_pos_of_nonneg (by norm_num : (0:ℝ) < 1/2)
      (intervalIntegral.integral_nonneg ht fun s _ => (ep s).le)) (ep t)
  have half (t : ℝ) (ht : 0 ≤ t) : x t ≤ 1/2 := by
    have dh (s) := (da s).sub ((de s).div_const 2)
    have h : AntitoneOn (fun s => A s - E s / 2) (Icc 0 t) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
        (fun s _ => (dh s).continuousAt.continuousWithinAt)
        (fun s _ => (dh s).hasDerivWithinAt)
      intro s hs
      nlinarith [mul_nonneg (ep s).le (show s ∈ Icc 0 t from interior_subset hs).1]
    have hh := h (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    change A t - E t / 2 ≤ A 0 - E 0 / 2 at hh
    rw [show A 0 = 1/2 by simp [A], show E 0 = 1 by simp [E]] at hh
    exact (div_le_iff₀ (ep t)).mpr (by linarith)
  have upper (t : ℝ) (ht : 0 ≤ t) : x t ≤ 2 / (2+t) := by
    have dh (s) := (dx s).mul ((hasDerivAt_id' s).const_add 2)
    apply (le_div_iff₀ (by linarith : 0 < 2+t)).mpr
    apply image_le_of_deriv_right_lt_deriv_boundary
      (fun s _ => (dh s).continuousAt.continuousWithinAt)
      (fun s _ => (dh s).hasDerivWithinAt) (B := fun _ => 2)
      (by norm_num [x0]) (fun s => hasDerivAt_const s 2) _ (right_mem_Icc.mpr ht)
    intro s hs he
    dsimp at he ⊢
    rw [he]
    linarith [half s hs.1, hs.1]
  have hy : Tendsto (fun t : ℝ => 2+t) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  refine ⟨fun t => ![x t, 2+t], ⟨by simp [x0], ?_⟩, ?_, ?_, hy⟩
  · intro t _
    rw [escape2D_massAction]
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact dx t
    · exact (hasDerivAt_id' t).const_add 2
  · intro t ht
    refine ⟨?_, half t ht, rfl⟩
    intro i
    fin_cases i
    · exact xp t ht
    · change 0 < 2+t
      linarith
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop hy) ((eventually_ge_atTop 0).mono fun t ht => (xp t ht).le)
      ((eventually_ge_atTop 0).mono upper)

end
end LowerEndotacticPersistence
