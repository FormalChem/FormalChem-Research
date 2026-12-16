import Stage7CClosure.AdaptiveWeights

namespace Stage7C.Adaptive
open Dyad
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768
set_option exponentiation.threshold 1024

private theorem upper0 : lin 0 ≤ 30609288710 * D := by decide +kernel
private theorem upper1 : lin 1 ≤ 8764691317 * D := by decide +kernel
private theorem upper2 : lin 2 ≤ 4493937811 * D := by decide +kernel
private theorem upper3 : lin 3 ≤ 867557814 * D := by decide +kernel
private theorem upper4 : lin 4 ≤ 238770787 * D := by decide +kernel
private theorem upper5 : lin 5 ≤ 36935785 * D := by decide +kernel
private theorem upper6 : lin 6 ≤ 3924010 * D := by decide +kernel
private theorem upper7 : lin 7 ≤ 335257 * D := by decide +kernel

private theorem step {i a b : Nat}
    (h : total lin i ≤ a) (k : lin i ≤ b) : total lin (i+1) ≤ a+b := by
  rw [total]
  exact Nat.add_le_add h k

theorem linear_ok : total lin 8 ≤ 47000000000 * D := by
  have h : total lin 0 ≤ 0 := le_rfl
  have h₄ := step (step (step (step h upper0) upper1) upper2) upper3
  have h₈ := step (step (step (step h₄ upper4) upper5) upper6) upper7
  exact h₈.trans (by decide +kernel)

end Stage7C.Adaptive
