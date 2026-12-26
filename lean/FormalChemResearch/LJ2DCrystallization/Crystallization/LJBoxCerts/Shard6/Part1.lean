module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Common
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.CollapsedData

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 512000000
set_option Elab.async false

open Set LJKernelIV LJMod36AtomicCert LJMod36Spectral LJMod36Operators
namespace LJBoxCerts


def _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_Covered (m : ℕ) (l u : ℚ) : Prop :=
  ∀ s ∈ Icc (l : ℝ) (u : ℝ),
    ∃ r : RI, checkHalfCellBox collapsedBox 16 m (18/1000000) r 6 = true ∧ r.Mem s

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_single_box {m : ℕ} {l u : ℚ}
    (hc : checkHalfCellBox collapsedBox 16 m (18/1000000) (intervalBox l u) 6 = true) :
    _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_Covered m l u :=
  fun _ hs => ⟨_, hc, intervalBox_mem hs⟩

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_join {m : ℕ} {l t u : ℚ} (a : _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_Covered m l t) (b : _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_Covered m t u) :
    _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_Covered m l u := by
  intro s hs
  rcases le_total s (t : ℝ) with h | h
  · exact a s ⟨hs.1, h⟩
  · exact b s ⟨h, hs.2⟩

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_curvature_bound {x : ℝ} (hlo : 12 ≤ x) (hhi : x < 29/2) :
    tail_curv_err x ≤ ((18/1000000 : ℚ) : ℝ) := by
  have he : tail_curv_err x = tail_curv_err 12 := by
    have h23 : ¬ 23 ≤ x := by linarith
    norm_num [tail_curv_err, finiteColumn, LJMod36AtomicCert.tailColumn,
      h23, not_le.mpr hhi, hlo]
  rw [he]
  push_cast
  simpa only [show (10 : ℝ) ^ 6 = 1000000 by norm_num] using
    lj_mod36_curvature_envelopes_certified.2.2.2.1.le

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard6_of_once {m : ℕ} {r : RI}
    (hc : checkHalfCellOnce collapsedBox 16 m (18/1000000) r 6 = true) :
    checkHalfCellBox collapsedBox 16 m (18/1000000) r 6 = true := by
  have ha := hc
  simp only [checkHalfCellOnce, Bool.and_eq_true] at ha
  exact Bool.and_eq_true_iff.mpr ⟨ha.1.1.1, Bool.or_eq_true_iff.mpr (.inl hc)⟩

-- Node 12, [12, 25/2].

end LJBoxCerts
