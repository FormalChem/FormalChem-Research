import Conjectures.LJCrystallization.Lean.LJBoxCerts.Common
import Conjectures.LJCrystallization.Lean.LJBoxCerts.CollapsedData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 512000000
set_option Elab.async false

open Set LJKernelIV LJMod36AtomicCert LJMod36Spectral LJMod36Operators
namespace LJBoxCerts

private def Covered (m : ℕ) (l u : ℚ) : Prop :=
  ∀ s ∈ Icc (l : ℝ) (u : ℝ),
    ∃ r : RI, checkHalfCellBox collapsedBox 16 m (14/10000) r 6 = true ∧ r.Mem s

private theorem single_box {m : ℕ} {l u : ℚ}
    (hc : checkHalfCellBox collapsedBox 16 m (14/10000) (intervalBox l u) 6 = true) :
    Covered m l u :=
  fun _ hs => ⟨_, hc, intervalBox_mem hs⟩

private theorem prepend_box {m : ℕ} {l t u : ℚ}
    (hc : checkHalfCellBox collapsedBox 16 m (14/10000) (intervalBox l t) 6 = true)
    (rest : Covered m t u) : Covered m l u := by
  intro s hs
  rcases le_total s (t : ℝ) with h | h
  · exact single_box hc s ⟨hs.1, h⟩
  · exact rest s ⟨h, hs.2⟩

private theorem curvature_bound {x : ℝ} (hlo : 2 ≤ x) (hhi : x < 12) :
    tail_curv_err x ≤ ((14/10000 : ℚ) : ℝ) := by
  have he : tail_curv_err x = tail_curv_err 2 := by
    have h23 : ¬ 23 ≤ x := by linarith
    have h29 : ¬ 29/2 ≤ x := by linarith
    norm_num [tail_curv_err, finiteColumn, LJMod36AtomicCert.tailColumn,
      h23, h29, not_le.mpr hhi, hlo]
  rw [he]
  push_cast
  exact lj_mod36_curvature_envelopes_certified.2.2.1.le

private theorem of_once {m : ℕ} {r : RI}
    (hc : checkHalfCellOnce collapsedBox 16 m (14/10000) r 6 = true) :
    checkHalfCellBox collapsedBox 16 m (14/10000) r 6 = true := by
  have ha := hc
  simp only [checkHalfCellOnce, Bool.and_eq_true] at ha
  exact Bool.and_eq_true_iff.mpr ⟨ha.1.1.1, Bool.or_eq_true_iff.mpr (.inl hc)⟩

-- Node 9, [9, 21/2].
private theorem box_0 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (9) (226/25)) 6 = true := by
  decide +kernel

-- Split at the rational midpoint so each half is checked independently.
private theorem box_1 :
    checkHalfCellOnce collapsedBox 16 9 (14/10000) (intervalBox (226/25) (21769/2400)) 6 = true := by
  decide +kernel

private theorem box_2 :
    checkHalfCellOnce collapsedBox 16 9 (14/10000) (intervalBox (21769/2400) (10921/1200)) 6 = true := by
  decide +kernel

private theorem box_3 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (10921/1200) (5497/600)) 6 = true := by
  decide +kernel

private theorem box_4 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (5497/600) (3689/400)) 6 = true := by
  decide +kernel

private theorem box_5 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (3689/400) (557/60)) 6 = true := by
  decide +kernel

private theorem box_6 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (557/60) (11213/1200)) 6 = true := by
  decide +kernel

private theorem box_7 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (11213/1200) (1881/200)) 6 = true := by
  decide +kernel

private theorem box_8 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (1881/200) (11359/1200)) 6 = true := by
  decide +kernel

private theorem box_9 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (11359/1200) (1429/150)) 6 = true := by
  decide +kernel

private theorem box_10 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (1429/150) (767/80)) 6 = true := by
  decide +kernel

private theorem box_11 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (767/80) (5789/600)) 6 = true := by
  decide +kernel

private theorem box_12 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (5789/600) (11651/1200)) 6 = true := by
  decide +kernel

private theorem box_13 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (11651/1200) (977/100)) 6 = true := by
  decide +kernel

private theorem box_14 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (977/100) (11797/1200)) 6 = true := by
  decide +kernel

private theorem box_15 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (11797/1200) (1187/120)) 6 = true := by
  decide +kernel

private theorem box_16 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (1187/120) (3981/400)) 6 = true := by
  decide +kernel

private theorem box_17 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (3981/400) (751/75)) 6 = true := by
  decide +kernel

private theorem box_18 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (751/75) (12089/1200)) 6 = true := by
  decide +kernel

private theorem box_19 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (12089/1200) (2027/200)) 6 = true := by
  decide +kernel

private theorem box_20 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (2027/200) (2447/240)) 6 = true := by
  decide +kernel

private theorem box_21 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (2447/240) (3077/300)) 6 = true := by
  decide +kernel

private theorem box_22 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (3077/300) (4127/400)) 6 = true := by
  decide +kernel

private theorem box_23 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (4127/400) (6227/600)) 6 = true := by
  decide +kernel

private theorem box_24 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (6227/600) (12527/1200)) 6 = true := by
  decide +kernel

private theorem box_25 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (12527/1200) (21/2)) 6 = true := by
  decide +kernel

-- Node 12, [21/2, 12].
private theorem box_26 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (21/2) (12673/1200)) 6 = true := by
  decide +kernel

private theorem box_27 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (12673/1200) (6373/600)) 6 = true := by
  decide +kernel

private theorem box_28 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (6373/600) (4273/400)) 6 = true := by
  decide +kernel

private theorem box_29 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (4273/400) (3223/300)) 6 = true := by
  decide +kernel

private theorem box_30 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (3223/300) (2593/240)) 6 = true := by
  decide +kernel

private theorem box_31 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (2593/240) (2173/200)) 6 = true := by
  decide +kernel

private theorem box_32 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (2173/200) (13111/1200)) 6 = true := by
  decide +kernel

private theorem box_33 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (13111/1200) (824/75)) 6 = true := by
  decide +kernel

private theorem box_34 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (824/75) (4419/400)) 6 = true := by
  decide +kernel

private theorem box_35 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (4419/400) (1333/120)) 6 = true := by
  decide +kernel

private theorem box_36 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (1333/120) (13403/1200)) 6 = true := by
  decide +kernel

private theorem box_37 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (13403/1200) (1123/100)) 6 = true := by
  decide +kernel

private theorem box_38 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (1123/100) (13549/1200)) 6 = true := by
  decide +kernel

private theorem box_39 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (13549/1200) (6811/600)) 6 = true := by
  decide +kernel

private theorem box_40 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (6811/600) (913/80)) 6 = true := by
  decide +kernel

private theorem box_41 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (913/80) (1721/150)) 6 = true := by
  decide +kernel

private theorem box_42 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (1721/150) (13841/1200)) 6 = true := by
  decide +kernel

private theorem box_43 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (13841/1200) (2319/200)) 6 = true := by
  decide +kernel

private theorem box_44 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (2319/200) (13987/1200)) 6 = true := by
  decide +kernel

private theorem box_45 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (13987/1200) (703/60)) 6 = true := by
  decide +kernel

private theorem box_46 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (703/60) (4711/400)) 6 = true := by
  decide +kernel

private theorem box_47 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (4711/400) (7103/600)) 6 = true := by
  decide +kernel

private theorem box_48 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (7103/600) (14279/1200)) 6 = true := by
  decide +kernel

-- Split at the rational midpoint so each half is checked independently.
private theorem box_49 :
    checkHalfCellOnce collapsedBox 16 12 (14/10000) (intervalBox (14279/1200) (28631/2400)) 6 = true := by
  decide +kernel

private theorem box_50 :
    checkHalfCellOnce collapsedBox 16 12 (14/10000) (intervalBox (28631/2400) (299/25)) 6 = true := by
  decide +kernel

private theorem box_51 :
    checkHalfCellBox collapsedBox 16 12 (14/10000) (intervalBox (299/25) (12)) 6 = true := by
  decide +kernel

private theorem left_cover : Covered 9 9 (21/2) :=
  prepend_box box_0 <|
  prepend_box (of_once box_1) <|
  prepend_box (of_once box_2) <|
  prepend_box box_3 <|
  prepend_box box_4 <|
  prepend_box box_5 <|
  prepend_box box_6 <|
  prepend_box box_7 <|
  prepend_box box_8 <|
  prepend_box box_9 <|
  prepend_box box_10 <|
  prepend_box box_11 <|
  prepend_box box_12 <|
  prepend_box box_13 <|
  prepend_box box_14 <|
  prepend_box box_15 <|
  prepend_box box_16 <|
  prepend_box box_17 <|
  prepend_box box_18 <|
  prepend_box box_19 <|
  prepend_box box_20 <|
  prepend_box box_21 <|
  prepend_box box_22 <|
  prepend_box box_23 <|
  prepend_box box_24 <|
  single_box box_25

private theorem right_cover : Covered 12 (21/2) 12 :=
  prepend_box box_26 <|
  prepend_box box_27 <|
  prepend_box box_28 <|
  prepend_box box_29 <|
  prepend_box box_30 <|
  prepend_box box_31 <|
  prepend_box box_32 <|
  prepend_box box_33 <|
  prepend_box box_34 <|
  prepend_box box_35 <|
  prepend_box box_36 <|
  prepend_box box_37 <|
  prepend_box box_38 <|
  prepend_box box_39 <|
  prepend_box box_40 <|
  prepend_box box_41 <|
  prepend_box box_42 <|
  prepend_box box_43 <|
  prepend_box box_44 <|
  prepend_box box_45 <|
  prepend_box box_46 <|
  prepend_box box_47 <|
  prepend_box box_48 <|
  prepend_box (of_once box_49) <|
  prepend_box (of_once box_50) <|
  single_box box_51

theorem shard5_half_cells (H : OperatorData)
    (ha : ∀ i, (a1WitBox i).Mem (H.a1_fin i)) (hb : ∀ i, (a2WitBox i).Mem (H.a2_fin i)) :
    ∀ s ∈ Icc (9 : ℝ) (12 : ℝ),
      ∃ i : Fin 10,
        (s ≠ finiteNodes i →
          tail_curv_err (min (finiteNodes i : ℝ) s) * (s - finiteNodes i) ^ 2 < JR_fin H s ∧
          tail_curv_err (min (finiteNodes i : ℝ) s) * (s - finiteNodes i) ^ 2 < JH_fin H s) := by
  intro s hs
  obtain ⟨i, hlo, hhi, r, hc, hr⟩ : ∃ i : Fin 10, 2 ≤ finiteNodes i ∧ finiteNodes i ≤ 12 ∧
      ∃ r : RI, checkHalfCellBox collapsedBox 16 (finiteNodes i) (14/10000) r 6 = true ∧ r.Mem s := by
    rcases le_total s ((21/2 : ℚ) : ℝ) with h | h
    · refine ⟨⟨4, by decide⟩, by decide, by decide, ?_⟩
      rw [show finiteNodes ⟨4, by decide⟩ = 9 by decide]
      exact left_cover s ⟨by push_cast; exact hs.1, h⟩
    · refine ⟨⟨5, by decide⟩, by decide, by decide, ?_⟩
      rw [show finiteNodes ⟨5, by decide⟩ = 12 by decide]
      exact right_cover s ⟨h, by push_cast; exact hs.2⟩
  refine ⟨i, fun hne => half_cell_fin H (collapsedBox_valid ha hb) i hc hr hne ?_⟩
  have hs2 : 2 ≤ s := le_trans (by norm_num : (2 : ℝ) ≤ 9) hs.1
  refine curvature_bound (le_min (by exact_mod_cast hlo) hs2) ?_
  rcases lt_or_eq_of_le (show (finiteNodes i : ℝ) ≤ 12 by exact_mod_cast hhi) with hlt | heq
  · exact lt_of_le_of_lt (min_le_left _ _) hlt
  · rw [heq] at hne
    exact lt_of_le_of_lt (min_le_right _ _) (lt_of_le_of_ne hs.2 hne)

end LJBoxCerts
