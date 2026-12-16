import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks131
import Stage7CClosure.Sign80Nodes13100
import Stage7CClosure.Sign80Nodes13101
import Stage7CClosure.Sign80Nodes13102
import Stage7CClosure.Sign80Nodes13103
import Stage7CClosure.Sign80Nodes13104
import Stage7CClosure.Sign80Nodes13105
import Stage7CClosure.Sign80Nodes13106
import Stage7CClosure.Sign80Nodes13107
import Stage7CClosure.Sign80Nodes13108
import Stage7CClosure.Sign80Nodes13109
import Stage7CClosure.Sign80Nodes13110
import Stage7CClosure.Sign80Nodes13111
import Stage7CClosure.Sign80Nodes13112
import Stage7CClosure.Sign80Nodes13113
import Stage7CClosure.Sign80Nodes13114

namespace Stage7C.Sign80.Lobatto.Band131
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region131.plan := by
  refine Lobatto.complete (m := 14) (ps := cells) outer131 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band131
