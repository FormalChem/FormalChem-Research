import BoundaryProductCheck
import BoundaryRateOps
import BoundaryRateTable
namespace RefinedBMV.AllNCubic
open BoundaryTable
set_option maxHeartbeats 0
set_option maxRecDepth 50000
theorem rate_guards : rateTerms.all (fun t => t.pow.rate ≤ 63 && 3*t.pow.step ≤ (63-t.pow.rate)*36) = true := by decide +kernel
theorem expanded_bucket0 : expandedRates (bucket 0 squareTerms) = bucket 0 rateTerms := by decide +kernel
theorem expanded_bucket1 : expandedRates (bucket 1 squareTerms) = bucket 1 rateTerms := by decide +kernel
theorem expanded_bucket2 : expandedRates (bucket 2 squareTerms) = bucket 2 rateTerms := by decide +kernel
theorem expanded_bucket3 : expandedRates (bucket 3 squareTerms) = bucket 3 rateTerms := by decide +kernel
theorem expanded_bucket4 : expandedRates (bucket 4 squareTerms) = bucket 4 rateTerms := by decide +kernel
theorem expanded_bucket5 : expandedRates (bucket 5 squareTerms) = bucket 5 rateTerms := by decide +kernel
theorem expanded_bucket6 : expandedRates (bucket 6 squareTerms) = bucket 6 rateTerms := by decide +kernel
theorem expanded_bucket7 : expandedRates (bucket 7 squareTerms) = bucket 7 rateTerms := by decide +kernel
theorem expanded_bucket8 : expandedRates (bucket 8 squareTerms) = bucket 8 rateTerms := by decide +kernel
theorem expanded_bucket9 : expandedRates (bucket 9 squareTerms) = bucket 9 rateTerms := by decide +kernel
theorem expanded_bucket10 : expandedRates (bucket 10 squareTerms) = bucket 10 rateTerms := by decide +kernel
theorem expanded_bucket11 : expandedRates (bucket 11 squareTerms) = bucket 11 rateTerms := by decide +kernel
theorem expanded_bucket12 : expandedRates (bucket 12 squareTerms) = bucket 12 rateTerms := by decide +kernel
theorem expanded_bucket13 : expandedRates (bucket 13 squareTerms) = bucket 13 rateTerms := by decide +kernel
theorem expanded_bucket14 : expandedRates (bucket 14 squareTerms) = bucket 14 rateTerms := by decide +kernel
theorem expanded_bucket15 : expandedRates (bucket 15 squareTerms) = bucket 15 rateTerms := by decide +kernel
end RefinedBMV.AllNCubic
