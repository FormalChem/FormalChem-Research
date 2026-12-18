import Conjectures.LJCrystallization.Lean.LJBoxCerts.Common
import Conjectures.LJCrystallization.Lean.LJBoxCerts.CollapsedData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 512000000
set_option Elab.async false

open Set LJMod36AtomicCert LJMod36Operators LJMod36Spectral
namespace LJBoxCerts

private def Covered (m : ℕ) (l u : ℚ) : Prop :=
  ∀ s ∈ Icc (l : ℝ) (u : ℝ), ∃ r : LJKernelIV.RI,
    checkHalfCellBox collapsedBox 16 m (14/10000) r 6 = true ∧ r.Mem s

private theorem single {m : ℕ} {l u : ℚ}
    (hc : checkHalfCellBox collapsedBox 16 m (14/10000) (intervalBox l u) 6 = true) :
    Covered m l u :=
  fun _ hs => ⟨_, hc, intervalBox_mem hs⟩

private theorem join {m : ℕ} {l t u : ℚ} (a : Covered m l t) (b : Covered m t u) :
    Covered m l u := by
  intro s hs
  rcases le_total s (t : ℝ) with h | h
  · exact a s ⟨hs.1, h⟩
  · exact b s ⟨h, hs.2⟩

private theorem curvature_bound {x : ℝ} (hl : 2 ≤ x) (hu : x ≤ 4) :
    tail_curv_err x ≤ ((14/10000 : ℚ) : ℝ) := by
  have he : tail_curv_err x = tail_curv_err 2 := by
    norm_num [tail_curv_err, finiteColumn, LJMod36AtomicCert.tailColumn,
      show ¬ 23 ≤ x by linarith, show ¬ 29/2 ≤ x by linarith, show ¬ 12 ≤ x by linarith, hl]
  rw [he]
  push_cast
  exact lj_mod36_curvature_envelopes_certified.2.2.1.le

-- Node 3, [2, 3].
private theorem box_0 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox 2 (103/50)) 6 = true := by
  decide +kernel

private theorem box_1 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (103/50) (53/25)) 6 = true := by
  decide +kernel

private theorem box_2 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (53/25) (109/50)) 6 = true := by
  decide +kernel

private theorem box_3 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (109/50) (56/25)) 6 = true := by
  decide +kernel

private theorem box_4 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (56/25) (23/10)) 6 = true := by
  decide +kernel

private theorem box_5 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (23/10) (59/25)) 6 = true := by
  decide +kernel

private theorem box_6 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (59/25) (121/50)) 6 = true := by
  decide +kernel

private theorem box_7 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (121/50) (62/25)) 6 = true := by
  decide +kernel

private theorem box_8 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (62/25) (127/50)) 6 = true := by
  decide +kernel

private theorem box_9 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (127/50) (13/5)) 6 = true := by
  decide +kernel

private theorem box_10 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (13/5) (133/50)) 6 = true := by
  decide +kernel

private theorem box_11 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (133/50) (68/25)) 6 = true := by
  decide +kernel

private theorem box_12 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (68/25) (139/50)) 6 = true := by
  decide +kernel

private theorem box_13 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (139/50) (71/25)) 6 = true := by
  decide +kernel

private theorem box_14 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (71/25) (29/10)) 6 = true := by
  decide +kernel

-- Split [29/10, 74/25] at 293/100 to check the halves in separate kernel reductions.
private theorem box_15 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (29/10) (293/100)) 6 = true := by
  decide +kernel

private theorem box_16 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (293/100) (74/25)) 6 = true := by
  decide +kernel

private theorem box_17 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (74/25) 3) 6 = true := by
  decide +kernel

private theorem left_three : Covered 3 2 3 :=
  join
    (join
      (join
        (join (single box_0) (single box_1))
        (join (single box_2) (single box_3)))
      (join
        (join (single box_4) (single box_5))
        (join (single box_6) (single box_7))))
    (join
      (join
        (join (single box_8) (single box_9))
        (join (single box_10) (single box_11)))
      (join
        (join (single box_12) (single box_13))
        (join
          (join (single box_14) (single box_15))
          (join (single box_16) (single box_17)))))

-- Node 3, [3, 7/2].
private theorem box_18 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox 3 (76/25)) 6 = true := by
  decide +kernel

private theorem box_19 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (76/25) (1239/400)) 6 = true := by
  decide +kernel

private theorem box_20 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (1239/400) (631/200)) 6 = true := by
  decide +kernel

private theorem box_21 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (631/200) (257/80)) 6 = true := by
  decide +kernel

private theorem box_22 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (257/80) (327/100)) 6 = true := by
  decide +kernel

private theorem box_23 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (327/100) (1331/400)) 6 = true := by
  decide +kernel

private theorem box_24 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (1331/400) (677/200)) 6 = true := by
  decide +kernel

private theorem box_25 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (677/200) (1377/400)) 6 = true := by
  decide +kernel

private theorem box_26 :
    checkHalfCellBox collapsedBox 16 3 (14/10000) (intervalBox (1377/400) (7/2)) 6 = true := by
  decide +kernel

private theorem right_three : Covered 3 3 (7/2) :=
  join
    (join
      (join (single box_18) (single box_19))
      (join (single box_20) (single box_21)))
    (join
      (join (single box_22) (single box_23))
      (join
        (single box_24)
        (join (single box_25) (single box_26))))

-- Node 4, [7/2, 4].
private theorem box_27 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (7/2) (1423/400)) 6 = true := by
  decide +kernel

private theorem box_28 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (1423/400) (723/200)) 6 = true := by
  decide +kernel

private theorem box_29 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (723/200) (1469/400)) 6 = true := by
  decide +kernel

private theorem box_30 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (1469/400) (373/100)) 6 = true := by
  decide +kernel

private theorem box_31 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (373/100) (303/80)) 6 = true := by
  decide +kernel

private theorem box_32 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (303/80) (769/200)) 6 = true := by
  decide +kernel

private theorem box_33 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (769/200) (1561/400)) 6 = true := by
  decide +kernel

private theorem box_34 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (1561/400) (99/25)) 6 = true := by
  decide +kernel

private theorem box_35 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (99/25) 4) 6 = true := by
  decide +kernel

private theorem left_four : Covered 4 (7/2) 4 :=
  join
    (join
      (join (single box_27) (single box_28))
      (join (single box_29) (single box_30)))
    (join
      (join (single box_31) (single box_32))
      (join
        (single box_33)
        (join (single box_34) (single box_35))))

theorem shard2_half_cells (H : OperatorData)
    (ha : ∀ i, (a1WitBox i).Mem (H.a1_fin i)) (hb : ∀ i, (a2WitBox i).Mem (H.a2_fin i)) :
    ∀ s ∈ Icc (2 : ℝ) (4 : ℝ),
      ∃ i : Fin 10,
        (s ≠ finiteNodes i →
          tail_curv_err (min (finiteNodes i : ℝ) s) * (s - finiteNodes i) ^ 2 < JR_fin H s ∧
          tail_curv_err (min (finiteNodes i : ℝ) s) * (s - finiteNodes i) ^ 2 < JH_fin H s) := by
  intro s hs
  obtain ⟨i, hi, r, hc, hr⟩ : ∃ i : Fin 10, 2 ≤ finiteNodes i ∧ ∃ r : LJKernelIV.RI,
      checkHalfCellBox collapsedBox 16 (finiteNodes i) (14/10000) r 6 = true ∧ r.Mem s := by
    rcases le_total s ((7/2 : ℚ) : ℝ) with h | h
    · refine ⟨⟨1, by decide⟩, by decide, ?_⟩
      rw [show finiteNodes ⟨1, by decide⟩ = 3 by decide]
      exact join left_three right_three s ⟨by push_cast; exact hs.1, h⟩
    · refine ⟨⟨2, by decide⟩, by decide, ?_⟩
      rw [show finiteNodes ⟨2, by decide⟩ = 4 by decide]
      exact left_four s ⟨h, by push_cast; exact hs.2⟩
  refine ⟨i, fun hne => half_cell_fin H (collapsedBox_valid ha hb) i hc hr hne ?_⟩
  exact curvature_bound (le_min (by exact_mod_cast hi) hs.1) ((min_le_right _ _).trans hs.2)

end LJBoxCerts
