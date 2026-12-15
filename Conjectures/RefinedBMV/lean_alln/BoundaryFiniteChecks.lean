import BoundaryGap

namespace RefinedBMV.AllNCubic

set_option maxRecDepth 50000
set_option maxHeartbeats 0

theorem boundary_gap_checks (n : ℕ) (hl : 1 ≤ n) (hh : n ≤ 35) :
    (boundaryGapExpr n).check (24*n+1) = true := by
  interval_cases n <;> decide +kernel

end RefinedBMV.AllNCubic
