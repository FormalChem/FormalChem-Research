import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks112
import Stage7CClosure.Sign80Nodes11200
import Stage7CClosure.Sign80Nodes11201
import Stage7CClosure.Sign80Nodes11202
import Stage7CClosure.Sign80Nodes11203
import Stage7CClosure.Sign80Nodes11204
import Stage7CClosure.Sign80Nodes11205
import Stage7CClosure.Sign80Nodes11206
import Stage7CClosure.Sign80Nodes11207
import Stage7CClosure.Sign80Nodes11208
import Stage7CClosure.Sign80Nodes11209
import Stage7CClosure.Sign80Nodes11210
import Stage7CClosure.Sign80Nodes11211
import Stage7CClosure.Sign80Nodes11212
import Stage7CClosure.Sign80Nodes11213
import Stage7CClosure.Sign80Nodes11214
import Stage7CClosure.Sign80Nodes11215
import Stage7CClosure.Sign80Nodes11216

namespace Stage7C.Sign80.Lobatto.Band112
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region112.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer112 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band112
