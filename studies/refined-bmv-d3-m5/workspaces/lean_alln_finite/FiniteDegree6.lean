import FiniteChecks

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000000

namespace RefinedBMV.AllNCubicFinite
theorem factors_6 : factorCheck 6 = true := by decide +kernel
theorem square_6 : (square 6).checkSign = true := by decide +kernel
end RefinedBMV.AllNCubicFinite
