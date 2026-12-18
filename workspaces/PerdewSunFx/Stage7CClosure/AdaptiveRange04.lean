import Stage7CClosure.AdaptiveProjection

namespace Stage7C.Adaptive
open Signed Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

theorem mid16 : checkE coefficients 29016557992082264656448879524921738927 30972160754776898005972893393832110838 760 = true := by decide +kernel

theorem mid17 : checkE coefficients 30972160754776898005972893393832110838 33044480369325413248464844753091579246 760 = true := by decide +kernel

theorem mid18 : checkE coefficients 33044480369325413248464844753091579246 35235218247562415076242050475737302991 760 = true := by decide +kernel

theorem mid19 : checkE coefficients 35235218247562415076242050475737302991 37549818907358638504719924555488190365 760 = true := by decide +kernel

end Stage7C.Adaptive
