import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks073
import Stage7CClosure.Sign80Nodes07300
import Stage7CClosure.Sign80Nodes07301
import Stage7CClosure.Sign80Nodes07302
import Stage7CClosure.Sign80Nodes07303
import Stage7CClosure.Sign80Nodes07304
import Stage7CClosure.Sign80Nodes07305
import Stage7CClosure.Sign80Nodes07306
import Stage7CClosure.Sign80Nodes07307
import Stage7CClosure.Sign80Nodes07308
import Stage7CClosure.Sign80Nodes07309
import Stage7CClosure.Sign80Nodes07310
import Stage7CClosure.Sign80Nodes07311
import Stage7CClosure.Sign80Nodes07312
import Stage7CClosure.Sign80Nodes07313
import Stage7CClosure.Sign80Nodes07314

namespace Stage7C.Sign80.Lobatto.Band073
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region073.plan := by
  refine Lobatto.complete (m := 14) (ps := cells) outer073 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band073
