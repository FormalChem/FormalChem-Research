import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks110
import Stage7CClosure.Sign80Nodes11000
import Stage7CClosure.Sign80Nodes11001
import Stage7CClosure.Sign80Nodes11002
import Stage7CClosure.Sign80Nodes11003
import Stage7CClosure.Sign80Nodes11004
import Stage7CClosure.Sign80Nodes11005
import Stage7CClosure.Sign80Nodes11006
import Stage7CClosure.Sign80Nodes11007
import Stage7CClosure.Sign80Nodes11008
import Stage7CClosure.Sign80Nodes11009
import Stage7CClosure.Sign80Nodes11010
import Stage7CClosure.Sign80Nodes11011
import Stage7CClosure.Sign80Nodes11012
import Stage7CClosure.Sign80Nodes11013
import Stage7CClosure.Sign80Nodes11014

namespace Stage7C.Sign80.Lobatto.Band110
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region110.plan := by
  refine Lobatto.complete (m := 14) (ps := cells) outer110 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band110
