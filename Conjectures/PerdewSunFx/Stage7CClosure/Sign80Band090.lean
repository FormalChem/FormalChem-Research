import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks090
import Stage7CClosure.Sign80Nodes09000
import Stage7CClosure.Sign80Nodes09001
import Stage7CClosure.Sign80Nodes09002
import Stage7CClosure.Sign80Nodes09003
import Stage7CClosure.Sign80Nodes09004
import Stage7CClosure.Sign80Nodes09005
import Stage7CClosure.Sign80Nodes09006
import Stage7CClosure.Sign80Nodes09007
import Stage7CClosure.Sign80Nodes09008
import Stage7CClosure.Sign80Nodes09009
import Stage7CClosure.Sign80Nodes09010
import Stage7CClosure.Sign80Nodes09011
import Stage7CClosure.Sign80Nodes09012
import Stage7CClosure.Sign80Nodes09013
import Stage7CClosure.Sign80Nodes09014
import Stage7CClosure.Sign80Nodes09015
import Stage7CClosure.Sign80Nodes09016

namespace Stage7C.Sign80.Lobatto.Band090
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region090.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer090 (by rfl) (by decide) (by decide) checked ?_
  intro i
  fin_cases i
  · exact At00.valid
  · exact At01.valid
  · exact At02.valid
  · exact At03.valid
  · exact At04.valid
  · exact At05.valid
  · exact At06.valid
  · exact At07.valid
  · exact At08.valid
  · exact At09.valid
  · exact At10.valid
  · exact At11.valid
  · exact At12.valid
  · exact At13.valid
  · exact At14.valid
  · exact At15.valid
  · exact At16.valid

end Stage7C.Sign80.Lobatto.Band090
