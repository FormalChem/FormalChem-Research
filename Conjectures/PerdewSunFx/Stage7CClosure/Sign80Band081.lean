import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks081
import Stage7CClosure.Sign80Nodes08100
import Stage7CClosure.Sign80Nodes08101
import Stage7CClosure.Sign80Nodes08102
import Stage7CClosure.Sign80Nodes08103
import Stage7CClosure.Sign80Nodes08104
import Stage7CClosure.Sign80Nodes08105
import Stage7CClosure.Sign80Nodes08106
import Stage7CClosure.Sign80Nodes08107
import Stage7CClosure.Sign80Nodes08108
import Stage7CClosure.Sign80Nodes08109
import Stage7CClosure.Sign80Nodes08110
import Stage7CClosure.Sign80Nodes08111
import Stage7CClosure.Sign80Nodes08112
import Stage7CClosure.Sign80Nodes08113
import Stage7CClosure.Sign80Nodes08114

namespace Stage7C.Sign80.Lobatto.Band081
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region081.plan := by
  refine Lobatto.complete (m := 14) (ps := cells) outer081 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band081
