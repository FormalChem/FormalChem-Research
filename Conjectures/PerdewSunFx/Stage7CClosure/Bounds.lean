import Stage7CClosure.Factors

namespace Stage7C

set_option maxHeartbeats 5000000

theorem eRows : blocksE.all (fun b => decide (b.rows.length ≤ 8) &&
    b.rows.all fun r => each (fun j => decide (r.mag j ≤ 36 * 2^52)) 57) = true := by
  decide +kernel

theorem yRows : blocksY.all (fun b => decide (b.rows.length ≤ 6) &&
    b.rows.all fun r => decide (r.mag 0 ≤ 2^48) &&
      each (fun j => decide (r.mag j ≤ 2^52)) 15) = true := by
  decide +kernel

theorem p_bounds : each (fun i =>
    decide (2^35 ≤ 25 * pN i) && decide (pN i ≤ 800 * 2^35)) 8 = true := by
  decide +kernel

theorem y_bounds : each (fun i =>
    decide (2^35 ≤ 32 * yN (i+1)) && decide (yN (i+1) ≤ 500 * 2^35)) 13 = true := by
  decide +kernel

/-- Every non-base block has a zero slow column, including all its contact rows. -/
theorem y_slow_other : each (fun i => each (fun j =>
    (row (block blocksY (i+1)) j).wt 1 == 0)
      (block blocksY (i+1)).rows.length) 6 = true := by decide +kernel

/-- In the base block only the last row contributes to the slow column. -/
theorem y_slow_first : each (fun j => (row (block blocksY 0) j).wt 1 == 0) 5 = true := by
  decide +kernel

end Stage7C
