import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks120
import Stage7CClosure.Sign80Nodes12000
import Stage7CClosure.Sign80Nodes12001
import Stage7CClosure.Sign80Nodes12002
import Stage7CClosure.Sign80Nodes12003
import Stage7CClosure.Sign80Nodes12004
import Stage7CClosure.Sign80Nodes12005
import Stage7CClosure.Sign80Nodes12006
import Stage7CClosure.Sign80Nodes12007
import Stage7CClosure.Sign80Nodes12008
import Stage7CClosure.Sign80Nodes12009
import Stage7CClosure.Sign80Nodes12010
import Stage7CClosure.Sign80Nodes12011
import Stage7CClosure.Sign80Nodes12012
import Stage7CClosure.Sign80Nodes12013
import Stage7CClosure.Sign80Nodes12014

namespace Stage7C.Sign80.Lobatto.Band120
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region120.plan := by
  refine Lobatto.complete (m := 14) (ps := cells) outer120 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band120
