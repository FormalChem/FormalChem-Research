import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks092
import Stage7CClosure.Sign80Nodes09200
import Stage7CClosure.Sign80Nodes09201
import Stage7CClosure.Sign80Nodes09202
import Stage7CClosure.Sign80Nodes09203
import Stage7CClosure.Sign80Nodes09204
import Stage7CClosure.Sign80Nodes09205
import Stage7CClosure.Sign80Nodes09206
import Stage7CClosure.Sign80Nodes09207
import Stage7CClosure.Sign80Nodes09208
import Stage7CClosure.Sign80Nodes09209
import Stage7CClosure.Sign80Nodes09210
import Stage7CClosure.Sign80Nodes09211
import Stage7CClosure.Sign80Nodes09212
import Stage7CClosure.Sign80Nodes09213
import Stage7CClosure.Sign80Nodes09214
import Stage7CClosure.Sign80Nodes09215
import Stage7CClosure.Sign80Nodes09216

namespace Stage7C.Sign80.Lobatto.Band092
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region092.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer092 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band092
