import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks124
import Stage7CClosure.Sign80Nodes12400
import Stage7CClosure.Sign80Nodes12401
import Stage7CClosure.Sign80Nodes12402
import Stage7CClosure.Sign80Nodes12403
import Stage7CClosure.Sign80Nodes12404
import Stage7CClosure.Sign80Nodes12405
import Stage7CClosure.Sign80Nodes12406
import Stage7CClosure.Sign80Nodes12407
import Stage7CClosure.Sign80Nodes12408
import Stage7CClosure.Sign80Nodes12409
import Stage7CClosure.Sign80Nodes12410
import Stage7CClosure.Sign80Nodes12411
import Stage7CClosure.Sign80Nodes12412
import Stage7CClosure.Sign80Nodes12413
import Stage7CClosure.Sign80Nodes12414
import Stage7CClosure.Sign80Nodes12415
import Stage7CClosure.Sign80Nodes12416

namespace Stage7C.Sign80.Lobatto.Band124
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region124.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer124 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band124
