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

-- Node 4, [4, 11/2].
private theorem box_0 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (4) (101/25)) 6 = true := by
  decide +kernel

-- Split at the rational midpoint so each half is checked independently.
private theorem box_1 :
    checkHalfCellOnce collapsedBox 16 4 (14/10000) (intervalBox (101/25) (9769/2400)) 6 = true := by
  decide +kernel

private theorem box_2 :
    checkHalfCellOnce collapsedBox 16 4 (14/10000) (intervalBox (9769/2400) (4921/1200)) 6 = true := by
  decide +kernel

private theorem box_3 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (4921/1200) (2497/600)) 6 = true := by
  decide +kernel

private theorem box_4 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (2497/600) (1689/400)) 6 = true := by
  decide +kernel

private theorem box_5 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (1689/400) (257/60)) 6 = true := by
  decide +kernel

private theorem box_6 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (257/60) (5213/1200)) 6 = true := by
  decide +kernel

private theorem box_7 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (5213/1200) (881/200)) 6 = true := by
  decide +kernel

private theorem box_8 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (881/200) (5359/1200)) 6 = true := by
  decide +kernel

private theorem box_9 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (5359/1200) (679/150)) 6 = true := by
  decide +kernel

private theorem box_10 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (679/150) (367/80)) 6 = true := by
  decide +kernel

private theorem box_11 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (367/80) (2789/600)) 6 = true := by
  decide +kernel

private theorem box_12 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (2789/600) (5651/1200)) 6 = true := by
  decide +kernel

private theorem box_13 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (5651/1200) (477/100)) 6 = true := by
  decide +kernel

private theorem box_14 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (477/100) (5797/1200)) 6 = true := by
  decide +kernel

private theorem box_15 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (5797/1200) (587/120)) 6 = true := by
  decide +kernel

private theorem box_16 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (587/120) (1981/400)) 6 = true := by
  decide +kernel

private theorem box_17 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (1981/400) (376/75)) 6 = true := by
  decide +kernel

private theorem box_18 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (376/75) (6089/1200)) 6 = true := by
  decide +kernel

private theorem box_19 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (6089/1200) (1027/200)) 6 = true := by
  decide +kernel

private theorem box_20 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (1027/200) (1247/240)) 6 = true := by
  decide +kernel

private theorem box_21 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (1247/240) (1577/300)) 6 = true := by
  decide +kernel

private theorem box_22 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (1577/300) (2127/400)) 6 = true := by
  decide +kernel

private theorem box_23 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (2127/400) (3227/600)) 6 = true := by
  decide +kernel

private theorem box_24 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (3227/600) (6527/1200)) 6 = true := by
  decide +kernel

private theorem box_25 :
    checkHalfCellBox collapsedBox 16 4 (14/10000) (intervalBox (6527/1200) (11/2)) 6 = true := by
  decide +kernel

-- Node 7, [11/2, 7].
private theorem box_26 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (11/2) (6673/1200)) 6 = true := by
  decide +kernel

private theorem box_27 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (6673/1200) (3373/600)) 6 = true := by
  decide +kernel

private theorem box_28 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (3373/600) (2273/400)) 6 = true := by
  decide +kernel

private theorem box_29 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (2273/400) (1723/300)) 6 = true := by
  decide +kernel

private theorem box_30 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (1723/300) (1393/240)) 6 = true := by
  decide +kernel

private theorem box_31 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (1393/240) (1173/200)) 6 = true := by
  decide +kernel

private theorem box_32 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (1173/200) (7111/1200)) 6 = true := by
  decide +kernel

private theorem box_33 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (7111/1200) (449/75)) 6 = true := by
  decide +kernel

private theorem box_34 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (449/75) (2419/400)) 6 = true := by
  decide +kernel

private theorem box_35 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (2419/400) (733/120)) 6 = true := by
  decide +kernel

private theorem box_36 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (733/120) (7403/1200)) 6 = true := by
  decide +kernel

private theorem box_37 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (7403/1200) (623/100)) 6 = true := by
  decide +kernel

private theorem box_38 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (623/100) (7549/1200)) 6 = true := by
  decide +kernel

private theorem box_39 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (7549/1200) (3811/600)) 6 = true := by
  decide +kernel

private theorem box_40 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (3811/600) (513/80)) 6 = true := by
  decide +kernel

private theorem box_41 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (513/80) (971/150)) 6 = true := by
  decide +kernel

private theorem box_42 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (971/150) (7841/1200)) 6 = true := by
  decide +kernel

private theorem box_43 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (7841/1200) (1319/200)) 6 = true := by
  decide +kernel

private theorem box_44 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (1319/200) (7987/1200)) 6 = true := by
  decide +kernel

private theorem box_45 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (7987/1200) (403/60)) 6 = true := by
  decide +kernel

private theorem box_46 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (403/60) (2711/400)) 6 = true := by
  decide +kernel

private theorem box_47 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (2711/400) (4103/600)) 6 = true := by
  decide +kernel

private theorem box_48 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (4103/600) (8279/1200)) 6 = true := by
  decide +kernel

-- Split at the rational midpoint so each half is checked independently.
private theorem box_49 :
    checkHalfCellOnce collapsedBox 16 7 (14/10000) (intervalBox (8279/1200) (16631/2400)) 6 = true := by
  decide +kernel

private theorem box_50 :
    checkHalfCellOnce collapsedBox 16 7 (14/10000) (intervalBox (16631/2400) (174/25)) 6 = true := by
  decide +kernel

private theorem box_51 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (174/25) (7)) 6 = true := by
  decide +kernel

private theorem left_cover : Covered 4 4 (11/2) :=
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

private theorem right_cover : Covered 7 (11/2) 7 :=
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

theorem shard3_half_cells (H : OperatorData)
    (ha : ∀ i, (a1WitBox i).Mem (H.a1_fin i)) (hb : ∀ i, (a2WitBox i).Mem (H.a2_fin i)) :
    ∀ s ∈ Icc (4 : ℝ) (7 : ℝ),
      ∃ i : Fin 10,
        (s ≠ finiteNodes i →
          tail_curv_err (min (finiteNodes i : ℝ) s) * (s - finiteNodes i) ^ 2 < JR_fin H s ∧
          tail_curv_err (min (finiteNodes i : ℝ) s) * (s - finiteNodes i) ^ 2 < JH_fin H s) := by
  intro s hs
  obtain ⟨i, hi, r, hc, hr⟩ : ∃ i : Fin 10, 2 ≤ finiteNodes i ∧ ∃ r : RI,
      checkHalfCellBox collapsedBox 16 (finiteNodes i) (14/10000) r 6 = true ∧ r.Mem s := by
    rcases le_total s ((11/2 : ℚ) : ℝ) with h | h
    · refine ⟨⟨2, by decide⟩, by decide, ?_⟩
      rw [show finiteNodes ⟨2, by decide⟩ = 4 by decide]
      exact left_cover s ⟨by push_cast; exact hs.1, h⟩
    · refine ⟨⟨3, by decide⟩, by decide, ?_⟩
      rw [show finiteNodes ⟨3, by decide⟩ = 7 by decide]
      exact right_cover s ⟨h, by push_cast; exact hs.2⟩
  refine ⟨i, fun hne => half_cell_fin H (collapsedBox_valid ha hb) i hc hr hne ?_⟩
  have hs2 : 2 ≤ s := le_trans (by norm_num : (2 : ℝ) ≤ 4) hs.1
  have hs12 : s < 12 := lt_of_le_of_lt hs.2 (by norm_num)
  exact curvature_bound (le_min (by exact_mod_cast hi) hs2) (lt_of_le_of_lt (min_le_right _ _) hs12)

end LJBoxCerts
