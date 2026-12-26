module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Common
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.CollapsedData

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 512000000
set_option Elab.async false

open Set LJMod36AtomicCert LJMod36Operators LJMod36Spectral
namespace LJBoxCerts


def _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_Covered (m : ℕ) (l u : ℚ) : Prop :=
  ∀ s ∈ Icc (l : ℝ) (u : ℝ), ∃ r : LJKernelIV.RI,
    checkHalfCellBox collapsedBox 16 m (14/10000) r 6 = true ∧ r.Mem s

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_single {m : ℕ} {l u : ℚ}
    (hc : checkHalfCellBox collapsedBox 16 m (14/10000) (intervalBox l u) 6 = true) :
    _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_Covered m l u :=
  fun _ hs => ⟨_, hc, intervalBox_mem hs⟩

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_join {m : ℕ} {l t u : ℚ} (a : _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_Covered m l t) (b : _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_Covered m t u) :
    _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_Covered m l u := by
  intro s hs
  rcases le_total s (t : ℝ) with h | h
  · exact a s ⟨hs.1, h⟩
  · exact b s ⟨h, hs.2⟩

theorem _ljp_Conjectures_LJCrystallization_Lean_LJBoxCerts_Shard2_curvature_bound {x : ℝ} (hl : 2 ≤ x) (hu : x ≤ 4) :
    tail_curv_err x ≤ ((14/10000 : ℚ) : ℝ) := by
  have he : tail_curv_err x = tail_curv_err 2 := by
    norm_num [tail_curv_err, finiteColumn, LJMod36AtomicCert.tailColumn,
      show ¬ 23 ≤ x by linarith, show ¬ 29/2 ≤ x by linarith, show ¬ 12 ≤ x by linarith, hl]
  rw [he]
  push_cast
  exact lj_mod36_curvature_envelopes_certified.2.2.1.le

-- Node 3, [2, 3].

end LJBoxCerts
