import Conjectures.LJCrystallization.Lean.LJBoxCerts.Common
import Conjectures.LJCrystallization.Lean.LJBoxCerts.CollapsedData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 512000000
set_option Elab.async false

open Set LJKernelIV LJMod36AtomicCert LJMod36Spectral LJMod36Operators
namespace LJBoxCerts

-- Prove the two inequalities separately so the kernel can release the
-- temporary arithmetic expressions for one before checking the other.
private theorem ofSides {err : ℚ} {r : RI}
    (hr : (admissible r && admissible (midpointBox r) &&
      checkSide 1 err r (evalSlackJetBox collapsedBox 16 6 r).1
        (evalSlackJetBox collapsedBox 16 0 (midpointBox r)).1.1) = true)
    (hh : checkSide 1 err r (evalSlackJetBox collapsedBox 16 6 r).2
      (evalSlackJetBox collapsedBox 16 0 (midpointBox r)).2.1 = true) :
    checkHalfCellBox collapsedBox 16 1 err r 6 = true := by
  have ha := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hr).1).1
  exact Bool.and_eq_true_iff.mpr ⟨ha, Bool.or_eq_true_iff.mpr
    (.inl (Bool.and_eq_true_iff.mpr ⟨hr, hh⟩))⟩

-- Keep each kernel computation local to one rational interval.
private theorem box_0 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (1/25) (38/375)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_1 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (38/375) (61/375)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_2 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (61/375) (28/125)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_3 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (28/125) (107/375)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_4 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (107/375) (26/75)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_5 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (26/75) (51/125)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_6 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (51/125) (176/375)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_7 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (176/375) (199/375)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_8 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (199/375) (74/125)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_9 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (74/125) (49/75)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_10 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (49/75) (268/375)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_11 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (268/375) (97/125)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_12 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (97/125) (314/375)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_13 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (314/375) (217/250)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_14 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (217/250) (337/375)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_15 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (337/375) (697/750)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_16 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (697/750) (1417/1500)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_17 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (1417/1500) (24/25)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_18 :
    checkHalfCellBox collapsedBox 16 1 (145/1000) (intervalBox (24/25) (1)) 6 = true := by
  decide +kernel

private theorem box_19 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (1) (26/25)) 6 = true := by
  decide +kernel

private theorem box_20 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (26/25) (107/100)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_21 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (107/100) (11/10)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_22 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (11/10) (29/25)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_23 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (29/25) (61/50)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_24 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (61/50) (32/25)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_25 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (32/25) (67/50)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_26 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (67/50) (7/5)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_27 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (7/5) (73/50)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_28 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (73/50) (38/25)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_29 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (38/25) (79/50)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_30 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (79/50) (41/25)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_31 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (41/25) (17/10)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_32 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (17/10) (44/25)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_33 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (44/25) (91/50)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_34 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (91/50) (47/25)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_35 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (47/25) (97/50)) 6 = true := by
  apply ofSides <;> decide +kernel

private theorem box_36 :
    checkHalfCellBox collapsedBox 16 1 (44/10000) (intervalBox (97/50) (2)) 6 = true := by
  apply ofSides <;> decide +kernel

private def Covered (err l u : ℚ) : Prop :=
  ∀ s ∈ Icc (l : ℝ) (u : ℝ), ∃ r : RI,
    checkHalfCellBox collapsedBox 16 1 err r 6 = true ∧ r.Mem s

private theorem singleBox {err l u : ℚ}
    (hc : checkHalfCellBox collapsedBox 16 1 err (intervalBox l u) 6 = true) :
    Covered err l u :=
  fun _ hs => ⟨_, hc, intervalBox_mem hs⟩

private theorem joinBoxes {err l m u : ℚ} (hl : Covered err l m) (hr : Covered err m u) :
    Covered err l u := by
  intro s hs
  rcases le_total s (m : ℝ) with h | h
  · exact hl s ⟨hs.1, h⟩
  · exact hr s ⟨h, hs.2⟩

private theorem leftCover : Covered (145/1000) (1/25) (1) :=
  joinBoxes
    (joinBoxes
      (joinBoxes
        (joinBoxes (singleBox box_0) (singleBox box_1))
        (joinBoxes (singleBox box_2) (singleBox box_3)))
      (joinBoxes
        (joinBoxes (singleBox box_4) (singleBox box_5))
        (joinBoxes
          (singleBox box_6)
          (joinBoxes (singleBox box_7) (singleBox box_8)))))
    (joinBoxes
      (joinBoxes
        (joinBoxes (singleBox box_9) (singleBox box_10))
        (joinBoxes
          (singleBox box_11)
          (joinBoxes (singleBox box_12) (singleBox box_13))))
      (joinBoxes
        (joinBoxes (singleBox box_14) (singleBox box_15))
        (joinBoxes
          (singleBox box_16)
          (joinBoxes (singleBox box_17) (singleBox box_18)))))

private theorem rightCover : Covered (44/10000) (1) (2) :=
  joinBoxes
    (joinBoxes
      (joinBoxes
        (joinBoxes (singleBox box_19) (singleBox box_20))
        (joinBoxes (singleBox box_21) (singleBox box_22)))
      (joinBoxes
        (joinBoxes (singleBox box_23) (singleBox box_24))
        (joinBoxes
          (singleBox box_25)
          (joinBoxes (singleBox box_26) (singleBox box_27)))))
    (joinBoxes
      (joinBoxes
        (joinBoxes (singleBox box_28) (singleBox box_29))
        (joinBoxes (singleBox box_30) (singleBox box_31)))
      (joinBoxes
        (joinBoxes (singleBox box_32) (singleBox box_33))
        (joinBoxes
          (singleBox box_34)
          (joinBoxes (singleBox box_35) (singleBox box_36)))))

theorem shard1_half_cells (H : OperatorData)
    (ha : ∀ i, (a1WitBox i).Mem (H.a1_fin i)) (hb : ∀ i, (a2WitBox i).Mem (H.a2_fin i)) :
    ∀ s ∈ Icc (1/25 : ℝ) (2 : ℝ),
      ∃ i : Fin 10,
        (s ≠ finiteNodes i →
          tail_curv_err (min (finiteNodes i : ℝ) s) * (s - finiteNodes i) ^ 2 < JR_fin H s ∧
          tail_curv_err (min (finiteNodes i : ℝ) s) * (s - finiteNodes i) ^ 2 < JH_fin H s) := by
  intro s hs
  refine ⟨⟨0, by decide⟩, ?_⟩
  intro hne
  have hn : finiteNodes ⟨0, by decide⟩ = 1 := rfl
  rcases lt_or_ge s 1 with h | h
  · obtain ⟨r, hc, hr⟩ := leftCover s (by push_cast; exact ⟨hs.1, h.le⟩)
    rw [← hn] at hc
    refine half_cell_fin H (collapsedBox_valid ha hb) ⟨0, by decide⟩ hc hr hne ?_
    rw [hn, Nat.cast_one, min_eq_right h.le]
    push_cast
    have he : tail_curv_err s = tail_curv_err 0 := by
      norm_num [tail_curv_err, finiteColumn, LJMod36AtomicCert.tailColumn, not_le.mpr h,
        show ¬ (2 : ℝ) ≤ s by linarith only [h], show ¬ (12 : ℝ) ≤ s by linarith only [h],
        show ¬ (29/2 : ℝ) ≤ s by linarith only [h], show ¬ (23 : ℝ) ≤ s by linarith only [h]]
    rw [he]
    exact lj_mod36_curvature_envelopes_certified.1.le
  · obtain ⟨r, hc, hr⟩ := rightCover s (by push_cast; exact ⟨h, hs.2⟩)
    rw [← hn] at hc
    refine half_cell_fin H (collapsedBox_valid ha hb) ⟨0, by decide⟩ hc hr hne ?_
    rw [hn, Nat.cast_one, min_eq_left h]
    push_cast
    exact lj_mod36_curvature_envelopes_certified.2.1.le

end LJBoxCerts
