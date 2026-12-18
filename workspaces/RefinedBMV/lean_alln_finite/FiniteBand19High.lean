import BandedArithmetic

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000000

namespace RefinedBMV.AllNCubicFinite
theorem upper_band_19 : bandCheck 19 true = true := by decide +kernel
end RefinedBMV.AllNCubicFinite
