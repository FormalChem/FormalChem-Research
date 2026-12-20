import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks084
import Stage7CClosure.Sign80Nodes08400
import Stage7CClosure.Sign80Nodes08401
import Stage7CClosure.Sign80Nodes08402
import Stage7CClosure.Sign80Nodes08403
import Stage7CClosure.Sign80Nodes08404
import Stage7CClosure.Sign80Nodes08405
import Stage7CClosure.Sign80Nodes08406
import Stage7CClosure.Sign80Nodes08407
import Stage7CClosure.Sign80Nodes08408
import Stage7CClosure.Sign80Nodes08409
import Stage7CClosure.Sign80Nodes08410
import Stage7CClosure.Sign80Nodes08411
import Stage7CClosure.Sign80Nodes08412
import Stage7CClosure.Sign80Nodes08413
import Stage7CClosure.Sign80Nodes08414
import Stage7CClosure.Sign80Nodes08415
import Stage7CClosure.Sign80Nodes08416

namespace Stage7C.Sign80.Lobatto.Band084
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region084.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer084 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band084
