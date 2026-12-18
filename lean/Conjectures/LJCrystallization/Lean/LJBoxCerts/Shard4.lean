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

-- Node 7, [7, 8].
private theorem box_0 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (7) (176/25)) 6 = true := by
  decide +kernel

-- Split at the rational midpoint so each half is checked independently.
private theorem box_1 :
    checkHalfCellOnce collapsedBox 16 7 (14/10000) (intervalBox (176/25) (707/100)) 6 = true := by
  decide +kernel

private theorem box_2 :
    checkHalfCellOnce collapsedBox 16 7 (14/10000) (intervalBox (707/100) (71/10)) 6 = true := by
  decide +kernel

private theorem box_3 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (71/10) (179/25)) 6 = true := by
  decide +kernel

private theorem box_4 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (179/25) (361/50)) 6 = true := by
  decide +kernel

private theorem box_5 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (361/50) (182/25)) 6 = true := by
  decide +kernel

private theorem box_6 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (182/25) (367/50)) 6 = true := by
  decide +kernel

private theorem box_7 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (367/50) (37/5)) 6 = true := by
  decide +kernel

private theorem box_8 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (37/5) (373/50)) 6 = true := by
  decide +kernel

private theorem box_9 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (373/50) (188/25)) 6 = true := by
  decide +kernel

private theorem box_10 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (188/25) (379/50)) 6 = true := by
  decide +kernel

private theorem box_11 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (379/50) (191/25)) 6 = true := by
  decide +kernel

private theorem box_12 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (191/25) (77/10)) 6 = true := by
  decide +kernel

private theorem box_13 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (77/10) (194/25)) 6 = true := by
  decide +kernel

private theorem box_14 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (194/25) (391/50)) 6 = true := by
  decide +kernel

private theorem box_15 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (391/50) (197/25)) 6 = true := by
  decide +kernel

private theorem box_16 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (197/25) (397/50)) 6 = true := by
  decide +kernel

private theorem box_17 :
    checkHalfCellBox collapsedBox 16 7 (14/10000) (intervalBox (397/50) (8)) 6 = true := by
  decide +kernel

-- Node 9, [8, 9].
private theorem box_18 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (8) (403/50)) 6 = true := by
  decide +kernel

private theorem box_19 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (403/50) (203/25)) 6 = true := by
  decide +kernel

private theorem box_20 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (203/25) (409/50)) 6 = true := by
  decide +kernel

private theorem box_21 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (409/50) (206/25)) 6 = true := by
  decide +kernel

private theorem box_22 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (206/25) (83/10)) 6 = true := by
  decide +kernel

private theorem box_23 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (83/10) (209/25)) 6 = true := by
  decide +kernel

private theorem box_24 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (209/25) (421/50)) 6 = true := by
  decide +kernel

private theorem box_25 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (421/50) (212/25)) 6 = true := by
  decide +kernel

private theorem box_26 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (212/25) (427/50)) 6 = true := by
  decide +kernel

private theorem box_27 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (427/50) (43/5)) 6 = true := by
  decide +kernel

private theorem box_28 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (43/5) (433/50)) 6 = true := by
  decide +kernel

private theorem box_29 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (433/50) (218/25)) 6 = true := by
  decide +kernel

private theorem box_30 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (218/25) (439/50)) 6 = true := by
  decide +kernel

private theorem box_31 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (439/50) (221/25)) 6 = true := by
  decide +kernel

private theorem box_32 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (221/25) (89/10)) 6 = true := by
  decide +kernel

-- Split at the rational midpoint so each half is checked independently.
private theorem box_33 :
    checkHalfCellOnce collapsedBox 16 9 (14/10000) (intervalBox (89/10) (893/100)) 6 = true := by
  decide +kernel

private theorem box_34 :
    checkHalfCellOnce collapsedBox 16 9 (14/10000) (intervalBox (893/100) (224/25)) 6 = true := by
  decide +kernel

private theorem box_35 :
    checkHalfCellBox collapsedBox 16 9 (14/10000) (intervalBox (224/25) (9)) 6 = true := by
  decide +kernel

private theorem left_cover : Covered 7 7 8 :=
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
  single_box box_17

private theorem right_cover : Covered 9 8 9 :=
  prepend_box box_18 <|
  prepend_box box_19 <|
  prepend_box box_20 <|
  prepend_box box_21 <|
  prepend_box box_22 <|
  prepend_box box_23 <|
  prepend_box box_24 <|
  prepend_box box_25 <|
  prepend_box box_26 <|
  prepend_box box_27 <|
  prepend_box box_28 <|
  prepend_box box_29 <|
  prepend_box box_30 <|
  prepend_box box_31 <|
  prepend_box box_32 <|
  prepend_box (of_once box_33) <|
  prepend_box (of_once box_34) <|
  single_box box_35

theorem shard4_half_cells (H : OperatorData)
    (ha : ∀ i, (a1WitBox i).Mem (H.a1_fin i)) (hb : ∀ i, (a2WitBox i).Mem (H.a2_fin i)) :
    ∀ s ∈ Icc (7 : ℝ) (9 : ℝ),
      ∃ i : Fin 10,
        (s ≠ finiteNodes i →
          tail_curv_err (min (finiteNodes i : ℝ) s) * (s - finiteNodes i) ^ 2 < JR_fin H s ∧
          tail_curv_err (min (finiteNodes i : ℝ) s) * (s - finiteNodes i) ^ 2 < JH_fin H s) := by
  intro s hs
  obtain ⟨i, hi, r, hc, hr⟩ : ∃ i : Fin 10, 2 ≤ finiteNodes i ∧ ∃ r : RI,
      checkHalfCellBox collapsedBox 16 (finiteNodes i) (14/10000) r 6 = true ∧ r.Mem s := by
    rcases le_total s ((8 : ℚ) : ℝ) with h | h
    · refine ⟨⟨3, by decide⟩, by decide, ?_⟩
      rw [show finiteNodes ⟨3, by decide⟩ = 7 by decide]
      exact left_cover s ⟨by push_cast; exact hs.1, h⟩
    · refine ⟨⟨4, by decide⟩, by decide, ?_⟩
      rw [show finiteNodes ⟨4, by decide⟩ = 9 by decide]
      exact right_cover s ⟨h, by push_cast; exact hs.2⟩
  refine ⟨i, fun hne => half_cell_fin H (collapsedBox_valid ha hb) i hc hr hne ?_⟩
  have hs2 : 2 ≤ s := le_trans (by norm_num : (2 : ℝ) ≤ 7) hs.1
  have hs12 : s < 12 := lt_of_le_of_lt hs.2 (by norm_num)
  exact curvature_bound (le_min (by exact_mod_cast hi) hs2) (lt_of_le_of_lt (min_le_right _ _) hs12)

end LJBoxCerts
