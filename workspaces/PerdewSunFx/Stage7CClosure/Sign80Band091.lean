import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks091
import Stage7CClosure.Sign80Nodes09100
import Stage7CClosure.Sign80Nodes09101
import Stage7CClosure.Sign80Nodes09102
import Stage7CClosure.Sign80Nodes09103
import Stage7CClosure.Sign80Nodes09104
import Stage7CClosure.Sign80Nodes09105
import Stage7CClosure.Sign80Nodes09106
import Stage7CClosure.Sign80Nodes09107
import Stage7CClosure.Sign80Nodes09108
import Stage7CClosure.Sign80Nodes09109
import Stage7CClosure.Sign80Nodes09110
import Stage7CClosure.Sign80Nodes09111
import Stage7CClosure.Sign80Nodes09112
import Stage7CClosure.Sign80Nodes09113
import Stage7CClosure.Sign80Nodes09114
import Stage7CClosure.Sign80Nodes09115
import Stage7CClosure.Sign80Nodes09116

namespace Stage7C.Sign80.Lobatto.Band091
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region091.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer091 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band091
