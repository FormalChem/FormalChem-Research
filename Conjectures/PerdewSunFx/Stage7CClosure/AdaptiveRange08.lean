import Stage7CClosure.AdaptiveProjection

namespace Stage7C.Adaptive
open Signed Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

theorem long5 : checkE coefficients 64665219315453619965798930148688640295 66481986872444510422229887177766850776 145 = true := by decide +kernel

theorem long6 : checkE coefficients 66481986872444510422229887177766850776 68521979662135536510692817949320301204 145 = true := by decide +kernel

theorem long7 : checkE coefficients 68521979662135536510692817949320301204 70796767285002010138945477200001671698 145 = true := by decide +kernel

theorem long8 : checkE coefficients 70796767285002010138945477200001671698 73351607295844416122628493752599387429 145 = true := by decide +kernel

end Stage7C.Adaptive
