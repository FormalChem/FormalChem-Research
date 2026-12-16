import Stage7CClosure.AdaptiveProjection

namespace Stage7C.Adaptive
open Signed Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

theorem mid12 : checkE coefficients 22103381425716478832726961000337935943 23736056222203141580424232366795559821 760 = true := by decide +kernel

theorem mid13 : checkE coefficients 23736056222203141580424232366795559821 25416370550058735713006376178293631250 760 = true := by decide +kernel

theorem mid14 : checkE coefficients 25416370550058735713006376178293631250 27168824739701568799842755406567237539 760 = true := by decide +kernel

theorem mid15 : checkE coefficients 27168824739701568799842755406567237539 29016557992082264656448879524921738927 760 = true := by decide +kernel

end Stage7C.Adaptive
