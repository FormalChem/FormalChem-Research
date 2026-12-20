import Stage7CClosure.AdaptiveProjection

namespace Stage7C.Adaptive
open Signed Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

theorem mid4 : checkE coefficients 9806937814661446517014456186183559854 11307242770415864202424474830350225898 760 = true := by decide +kernel

theorem mid5 : checkE coefficients 11307242770415864202424474830350225898 12785089089953499949245910750426395240 760 = true := by decide +kernel

theorem mid6 : checkE coefficients 12785089089953499949245910750426395240 14263275691858056634530810045109996351 760 = true := by decide +kernel

theorem mid7 : checkE coefficients 14263275691858056634530810045109996351 15770046012583972150746632806817865991 760 = true := by decide +kernel

end Stage7C.Adaptive
