module

public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.Common
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBoxCerts.CollapsedData

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 512000000

open Set LJMod36AtomicCert LJMod36Operators
namespace LJBoxCerts

def originPoints : List ℚ :=
  [0, 1/1000, 2/1000, 3/1000, 4/1000, 5/1000, 6/1000, 7/1000,
   8/1000, 9/1000, 10/1000, 11/1000, 12/1000, 13/1000, 14/1000, 15/1000,
   16/1000, 17/1000, 18/1000, 19/1000, 20/1000, 21/1000, 22/1000, 23/1000,
   24/1000, 25/1000, 26/1000, 27/1000, 28/1000, 29/1000, 30/1000, 31/1000,
   32/1000, 33/1000, 34/1000, 35/1000, 36/1000, 37/1000, 38/1000, 39/1000,
   1/25]

theorem primal_check : checkOriginPrimalPosBox collapsedBox = true := by
  decide +kernel

theorem dual_check : checkOriginDualChain collapsedBox 16 originPoints 3 = true := by
  decide +kernel

theorem shard0_origin_primal (H : OperatorData)
    (ha : ∀ i, (a1WitBox i).Mem (H.a1_fin i)) (hb : ∀ i, (a2WitBox i).Mem (H.a2_fin i)) :
    ∀ s ∈ Ioc 0 (1/25 : ℝ), tail_curv_err 0 < JR_fin H s := by
  intro s hs
  rw [JR_fin_eq H hs.1]
  exact origin_primal_all_pos (collapsedBox_valid ha hb) primal_check s hs

theorem shard0_origin_dual_slope (H : OperatorData)
    (ha : ∀ i, (a1WitBox i).Mem (H.a1_fin i)) (hb : ∀ i, (a2WitBox i).Mem (H.a2_fin i)) :
    ∀ s ∈ Ioo 0 (1/25 : ℝ), 44 ≤ deriv (JH_fin H) s := by
  intro s hs
  refine origin_dual_chain_fin H (collapsedBox_valid ha hb) dual_check s ?_ ⟨hs.1, hs.2.le⟩
  change s ∈ Icc ((0 : ℚ) : ℝ) ((1/25 : ℚ) : ℝ)
  push_cast
  exact ⟨hs.1.le, hs.2.le⟩

end LJBoxCerts
