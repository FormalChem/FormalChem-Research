module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Shard1.Part2
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Shard1.Part3
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Shard1.Part4
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Shard1.Part5
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Shard1.Part6
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Shard1.Part7
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Shard1.Part8
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Shard1.Part9

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 512000000
set_option Elab.async false

open Set LJKernelIV LJMod36AtomicCert LJMod36Spectral LJMod36Operators
namespace LJBoxCerts

def Covered (err l u : ℚ) : Prop :=
  ∀ s ∈ Icc (l : ℝ) (u : ℝ), ∃ r : RI,
    checkHalfCellBox collapsedBox 16 1 err r 6 = true ∧ r.Mem s

theorem singleBox {err l u : ℚ}
    (hc : checkHalfCellBox collapsedBox 16 1 err (intervalBox l u) 6 = true) :
    Covered err l u :=
  fun _ hs => ⟨_, hc, intervalBox_mem hs⟩

theorem joinBoxes {err l m u : ℚ} (hl : Covered err l m) (hr : Covered err m u) :
    Covered err l u := by
  intro s hs
  rcases le_total s (m : ℝ) with h | h
  · exact hl s ⟨hs.1, h⟩
  · exact hr s ⟨h, hs.2⟩

theorem leftCover : Covered (145/1000) (1/25) (1) :=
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

theorem rightCover : Covered (44/10000) (1) (2) :=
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
