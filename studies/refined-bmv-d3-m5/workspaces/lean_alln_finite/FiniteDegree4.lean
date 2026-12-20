import FiniteChecks

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000000

namespace RefinedBMV.AllNCubicFinite
theorem factors_4 : factorCheck 4 = true := by decide +kernel
theorem square_4 : (square 4).checkSign = true := by decide +kernel
end RefinedBMV.AllNCubicFinite
