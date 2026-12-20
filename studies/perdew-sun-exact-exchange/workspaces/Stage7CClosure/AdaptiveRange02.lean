import Stage7CClosure.AdaptiveProjection

namespace Stage7C.Adaptive
open Signed Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

theorem mid8 : checkE coefficients 15770046012583972150746632806817865991 17306080616865088374820305784764867698 760 = true := by decide +kernel

theorem mid9 : checkE coefficients 17306080616865088374820305784764867698 18886351928845926599144217461677999272 760 = true := by decide +kernel

theorem mid10 : checkE coefficients 18886351928845926599144217461677999272 20489422159410467700520175237289059316 760 = true := by decide +kernel

theorem mid11 : checkE coefficients 20489422159410467700520175237289059316 22103381425716478832726961000337935943 760 = true := by decide +kernel

end Stage7C.Adaptive
