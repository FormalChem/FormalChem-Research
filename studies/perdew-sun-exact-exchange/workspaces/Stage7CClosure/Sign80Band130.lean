import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks130
import Stage7CClosure.Sign80Nodes13000
import Stage7CClosure.Sign80Nodes13001
import Stage7CClosure.Sign80Nodes13002
import Stage7CClosure.Sign80Nodes13003
import Stage7CClosure.Sign80Nodes13004
import Stage7CClosure.Sign80Nodes13005
import Stage7CClosure.Sign80Nodes13006
import Stage7CClosure.Sign80Nodes13007
import Stage7CClosure.Sign80Nodes13008
import Stage7CClosure.Sign80Nodes13009
import Stage7CClosure.Sign80Nodes13010
import Stage7CClosure.Sign80Nodes13011
import Stage7CClosure.Sign80Nodes13012
import Stage7CClosure.Sign80Nodes13013
import Stage7CClosure.Sign80Nodes13014

namespace Stage7C.Sign80.Lobatto.Band130
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region130.plan := by
  refine Lobatto.complete (m := 14) (ps := cells) outer130 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band130
