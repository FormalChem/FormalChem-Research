import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks132
import Stage7CClosure.Sign80Nodes13200
import Stage7CClosure.Sign80Nodes13201
import Stage7CClosure.Sign80Nodes13202
import Stage7CClosure.Sign80Nodes13203
import Stage7CClosure.Sign80Nodes13204
import Stage7CClosure.Sign80Nodes13205
import Stage7CClosure.Sign80Nodes13206
import Stage7CClosure.Sign80Nodes13207
import Stage7CClosure.Sign80Nodes13208
import Stage7CClosure.Sign80Nodes13209
import Stage7CClosure.Sign80Nodes13210

namespace Stage7C.Sign80.Lobatto.Band132
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region132.plan := by
  refine Lobatto.complete (m := 10) (ps := cells) outer132 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band132
