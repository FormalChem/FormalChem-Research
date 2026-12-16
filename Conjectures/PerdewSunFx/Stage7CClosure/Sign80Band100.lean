import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks100
import Stage7CClosure.Sign80Nodes10000
import Stage7CClosure.Sign80Nodes10001
import Stage7CClosure.Sign80Nodes10002
import Stage7CClosure.Sign80Nodes10003
import Stage7CClosure.Sign80Nodes10004
import Stage7CClosure.Sign80Nodes10005
import Stage7CClosure.Sign80Nodes10006
import Stage7CClosure.Sign80Nodes10007
import Stage7CClosure.Sign80Nodes10008
import Stage7CClosure.Sign80Nodes10009
import Stage7CClosure.Sign80Nodes10010
import Stage7CClosure.Sign80Nodes10011
import Stage7CClosure.Sign80Nodes10012
import Stage7CClosure.Sign80Nodes10013
import Stage7CClosure.Sign80Nodes10014
import Stage7CClosure.Sign80Nodes10015
import Stage7CClosure.Sign80Nodes10016

namespace Stage7C.Sign80.Lobatto.Band100
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region100.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer100 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band100
