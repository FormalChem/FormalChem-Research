import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks102
import Stage7CClosure.Sign80Nodes10200
import Stage7CClosure.Sign80Nodes10201
import Stage7CClosure.Sign80Nodes10202
import Stage7CClosure.Sign80Nodes10203
import Stage7CClosure.Sign80Nodes10204
import Stage7CClosure.Sign80Nodes10205
import Stage7CClosure.Sign80Nodes10206
import Stage7CClosure.Sign80Nodes10207
import Stage7CClosure.Sign80Nodes10208
import Stage7CClosure.Sign80Nodes10209
import Stage7CClosure.Sign80Nodes10210
import Stage7CClosure.Sign80Nodes10211
import Stage7CClosure.Sign80Nodes10212
import Stage7CClosure.Sign80Nodes10213
import Stage7CClosure.Sign80Nodes10214

namespace Stage7C.Sign80.Lobatto.Band102
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region102.plan := by
  refine Lobatto.complete (m := 14) (ps := cells) outer102 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band102
