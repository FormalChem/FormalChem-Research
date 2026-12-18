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
    ∃ r : RI, checkHalfCellBox collapsedBox 16 m (18/1000000) r 6 = true ∧ r.Mem s

private theorem single_box {m : ℕ} {l u : ℚ}
    (hc : checkHalfCellBox collapsedBox 16 m (18/1000000) (intervalBox l u) 6 = true) :
    Covered m l u :=
  fun _ hs => ⟨_, hc, intervalBox_mem hs⟩

private theorem join {m : ℕ} {l t u : ℚ} (a : Covered m l t) (b : Covered m t u) :
    Covered m l u := by
  intro s hs
  rcases le_total s (t : ℝ) with h | h
  · exact a s ⟨hs.1, h⟩
  · exact b s ⟨h, hs.2⟩

private theorem curvature_bound {x : ℝ} (hlo : 12 ≤ x) (hhi : x < 29/2) :
    tail_curv_err x ≤ ((18/1000000 : ℚ) : ℝ) := by
  have he : tail_curv_err x = tail_curv_err 12 := by
    have h23 : ¬ 23 ≤ x := by linarith
    norm_num [tail_curv_err, finiteColumn, LJMod36AtomicCert.tailColumn,
      h23, not_le.mpr hhi, hlo]
  rw [he]
  push_cast
  simpa only [show (10 : ℝ) ^ 6 = 1000000 by norm_num] using
    lj_mod36_curvature_envelopes_certified.2.2.2.1.le

private theorem of_once {m : ℕ} {r : RI}
    (hc : checkHalfCellOnce collapsedBox 16 m (18/1000000) r 6 = true) :
    checkHalfCellBox collapsedBox 16 m (18/1000000) r 6 = true := by
  have ha := hc
  simp only [checkHalfCellOnce, Bool.and_eq_true] at ha
  exact Bool.and_eq_true_iff.mpr ⟨ha.1.1.1, Bool.or_eq_true_iff.mpr (.inl hc)⟩

-- Node 12, [12, 25/2].
private theorem box_0 :
    checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox 12 (301/25)) 6 = true := by
  decide +kernel

private theorem box_1 :
    checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox (301/25) (4839/400)) 6 = true := by
  decide +kernel

private theorem box_2 :
    checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox (4839/400) (2431/200)) 6 = true := by
  decide +kernel

private theorem box_3 :
    checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox (2431/200) (977/80)) 6 = true := by
  decide +kernel

private theorem box_4 :
    checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox (977/80) (1227/100)) 6 = true := by
  decide +kernel

private theorem box_5 :
    checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox (1227/100) (4931/400)) 6 = true := by
  decide +kernel

private theorem box_6 :
    checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox (4931/400) (2477/200)) 6 = true := by
  decide +kernel

private theorem box_7 :
    checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox (2477/200) (4977/400)) 6 = true := by
  decide +kernel

private theorem box_8 :
    checkHalfCellBox collapsedBox 16 12 (18/1000000) (intervalBox (4977/400) (25/2)) 6 = true := by
  decide +kernel

private theorem right_twelve : Covered 12 12 (25/2) :=
  join
    (join
      (join (single_box box_0) (single_box box_1))
      (join (single_box box_2) (single_box box_3)))
    (join
      (join (single_box box_4) (single_box box_5))
      (join
        (single_box box_6)
        (join (single_box box_7) (single_box box_8))))

-- Node 13, [25/2, 13].
private theorem box_9 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (25/2) (5023/400)) 6 = true := by
  decide +kernel

private theorem box_10 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (5023/400) (2523/200)) 6 = true := by
  decide +kernel

private theorem box_11 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (2523/200) (5069/400)) 6 = true := by
  decide +kernel

private theorem box_12 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (5069/400) (1273/100)) 6 = true := by
  decide +kernel

private theorem box_13 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (1273/100) (1023/80)) 6 = true := by
  decide +kernel

private theorem box_14 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (1023/80) (2569/200)) 6 = true := by
  decide +kernel

private theorem box_15 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (2569/200) (5161/400)) 6 = true := by
  decide +kernel

private theorem box_16 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (5161/400) (324/25)) 6 = true := by
  decide +kernel

private theorem box_17 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (324/25) 13) 6 = true := by
  decide +kernel

private theorem left_thirteen : Covered 13 (25/2) 13 :=
  join
    (join
      (join (single_box box_9) (single_box box_10))
      (join (single_box box_11) (single_box box_12)))
    (join
      (join (single_box box_13) (single_box box_14))
      (join
        (single_box box_15)
        (join (single_box box_16) (single_box box_17))))

-- Node 13, [13, 29/2].
private theorem box_18 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox 13 (326/25)) 6 = true := by
  decide +kernel

-- Split [326/25, 15721/1200] at 31369/2400 for separate kernel reductions.
private theorem box_19 :
    checkHalfCellOnce collapsedBox 16 13 (18/1000000) (intervalBox (326/25) (31369/2400)) 6 = true := by
  decide +kernel

private theorem box_20 :
    checkHalfCellOnce collapsedBox 16 13 (18/1000000) (intervalBox (31369/2400) (15721/1200)) 6 = true := by
  decide +kernel

private theorem box_21 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (15721/1200) (7897/600)) 6 = true := by
  decide +kernel

private theorem box_22 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (7897/600) (5289/400)) 6 = true := by
  decide +kernel

private theorem box_23 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (5289/400) (797/60)) 6 = true := by
  decide +kernel

private theorem box_24 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (797/60) (16013/1200)) 6 = true := by
  decide +kernel

private theorem box_25 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (16013/1200) (2681/200)) 6 = true := by
  decide +kernel

private theorem box_26 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (2681/200) (16159/1200)) 6 = true := by
  decide +kernel

private theorem box_27 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (16159/1200) (2029/150)) 6 = true := by
  decide +kernel

private theorem box_28 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (2029/150) (1087/80)) 6 = true := by
  decide +kernel

private theorem box_29 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (1087/80) (8189/600)) 6 = true := by
  decide +kernel

private theorem box_30 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (8189/600) (16451/1200)) 6 = true := by
  decide +kernel

private theorem box_31 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (16451/1200) (1377/100)) 6 = true := by
  decide +kernel

private theorem box_32 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (1377/100) (16597/1200)) 6 = true := by
  decide +kernel

private theorem box_33 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (16597/1200) (1667/120)) 6 = true := by
  decide +kernel

private theorem box_34 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (1667/120) (5581/400)) 6 = true := by
  decide +kernel

private theorem box_35 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (5581/400) (1051/75)) 6 = true := by
  decide +kernel

private theorem box_36 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (1051/75) (16889/1200)) 6 = true := by
  decide +kernel

private theorem box_37 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (16889/1200) (2827/200)) 6 = true := by
  decide +kernel

private theorem box_38 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (2827/200) (3407/240)) 6 = true := by
  decide +kernel

private theorem box_39 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (3407/240) (4277/300)) 6 = true := by
  decide +kernel

private theorem box_40 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (4277/300) (5727/400)) 6 = true := by
  decide +kernel

private theorem box_41 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (5727/400) (8627/600)) 6 = true := by
  decide +kernel

private theorem box_42 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (8627/600) (17327/1200)) 6 = true := by
  decide +kernel

private theorem box_43 :
    checkHalfCellBox collapsedBox 16 13 (18/1000000) (intervalBox (17327/1200) (29/2)) 6 = true := by
  decide +kernel

private theorem right_thirteen : Covered 13 13 (29/2) :=
  join
    (join
      (join
        (join
          (single_box box_18)
          (join (single_box (of_once box_19)) (single_box (of_once box_20))))
        (join
          (single_box box_21)
          (join (single_box box_22) (single_box box_23))))
      (join
        (join
          (single_box box_24)
          (join (single_box box_25) (single_box box_26)))
        (join
          (join (single_box box_27) (single_box box_28))
          (join (single_box box_29) (single_box box_30)))))
    (join
      (join
        (join
          (single_box box_31)
          (join (single_box box_32) (single_box box_33)))
        (join
          (single_box box_34)
          (join (single_box box_35) (single_box box_36))))
      (join
        (join
          (single_box box_37)
          (join (single_box box_38) (single_box box_39)))
        (join
          (join (single_box box_40) (single_box box_41))
          (join (single_box box_42) (single_box box_43)))))

theorem shard6_half_cells (H : OperatorData)
    (ha : ∀ i, (a1WitBox i).Mem (H.a1_fin i)) (hb : ∀ i, (a2WitBox i).Mem (H.a2_fin i)) :
    ∀ s ∈ Icc (12 : ℝ) (29 / 2 : ℝ),
      ∃ i : Fin 10,
        (s ≠ finiteNodes i →
          tail_curv_err (min (finiteNodes i : ℝ) s) * (s - finiteNodes i) ^ 2 < JR_fin H s ∧
          tail_curv_err (min (finiteNodes i : ℝ) s) * (s - finiteNodes i) ^ 2 < JH_fin H s) := by
  intro s hs
  obtain ⟨i, hlo, hhi, r, hc, hr⟩ : ∃ i : Fin 10, 12 ≤ finiteNodes i ∧ finiteNodes i ≤ 13 ∧
      ∃ r : RI, checkHalfCellBox collapsedBox 16 (finiteNodes i) (18/1000000) r 6 = true ∧
        r.Mem s := by
    rcases le_total s ((25/2 : ℚ) : ℝ) with h | h
    · refine ⟨⟨5, by decide⟩, by decide, by decide, ?_⟩
      rw [show finiteNodes ⟨5, by decide⟩ = 12 by decide]
      exact right_twelve s ⟨by push_cast; exact hs.1, h⟩
    · refine ⟨⟨6, by decide⟩, by decide, by decide, ?_⟩
      rw [show finiteNodes ⟨6, by decide⟩ = 13 by decide]
      exact join left_thirteen right_thirteen s ⟨h, by push_cast; exact hs.2⟩
  refine ⟨i, fun hne => half_cell_fin H (collapsedBox_valid ha hb) i hc hr hne ?_⟩
  have hnode : (finiteNodes i : ℝ) ≤ 13 := by exact_mod_cast hhi
  exact curvature_bound (le_min (by exact_mod_cast hlo) hs.1)
    (lt_of_le_of_lt ((min_le_left _ _).trans hnode) (by norm_num))

end LJBoxCerts
