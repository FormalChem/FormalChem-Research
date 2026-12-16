import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks082
import Stage7CClosure.Sign80Nodes08200
import Stage7CClosure.Sign80Nodes08201
import Stage7CClosure.Sign80Nodes08202
import Stage7CClosure.Sign80Nodes08203
import Stage7CClosure.Sign80Nodes08204
import Stage7CClosure.Sign80Nodes08205
import Stage7CClosure.Sign80Nodes08206
import Stage7CClosure.Sign80Nodes08207
import Stage7CClosure.Sign80Nodes08208
import Stage7CClosure.Sign80Nodes08209
import Stage7CClosure.Sign80Nodes08210
import Stage7CClosure.Sign80Nodes08211
import Stage7CClosure.Sign80Nodes08212
import Stage7CClosure.Sign80Nodes08213
import Stage7CClosure.Sign80Nodes08214
import Stage7CClosure.Sign80Nodes08215
import Stage7CClosure.Sign80Nodes08216

namespace Stage7C.Sign80.Lobatto.Band082
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region082.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer082 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band082
