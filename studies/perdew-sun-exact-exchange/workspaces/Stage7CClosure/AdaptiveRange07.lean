import Stage7CClosure.AdaptiveProjection

namespace Stage7C.Adaptive
open Signed Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

theorem long1 : checkE coefficients 58999858188586915487597206309557131343 60234402615776080233042329385319586414 145 = true := by decide +kernel

theorem long2 : checkE coefficients 60234402615776080233042329385319586414 61571372035408447455989928217919003717 145 = true := by decide +kernel

theorem long3 : checkE coefficients 61571372035408447455989928217919003717 63037308472103850356590146026735061172 145 = true := by decide +kernel

theorem long4 : checkE coefficients 63037308472103850356590146026735061172 64665219315453619965798930148688640295 145 = true := by decide +kernel

end Stage7C.Adaptive
