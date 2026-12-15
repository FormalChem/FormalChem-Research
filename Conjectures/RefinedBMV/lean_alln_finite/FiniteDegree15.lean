import FiniteChecks

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000000

namespace RefinedBMV.AllNCubicFinite
theorem factors_15 : factorCheck 15 = true := by decide +kernel
theorem square_15 : (square 15).checkSign = true := by decide +kernel
end RefinedBMV.AllNCubicFinite
