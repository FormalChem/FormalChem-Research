import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks123
import Stage7CClosure.Sign80Nodes12300
import Stage7CClosure.Sign80Nodes12301
import Stage7CClosure.Sign80Nodes12302
import Stage7CClosure.Sign80Nodes12303
import Stage7CClosure.Sign80Nodes12304
import Stage7CClosure.Sign80Nodes12305
import Stage7CClosure.Sign80Nodes12306
import Stage7CClosure.Sign80Nodes12307
import Stage7CClosure.Sign80Nodes12308
import Stage7CClosure.Sign80Nodes12309
import Stage7CClosure.Sign80Nodes12310
import Stage7CClosure.Sign80Nodes12311
import Stage7CClosure.Sign80Nodes12312
import Stage7CClosure.Sign80Nodes12313
import Stage7CClosure.Sign80Nodes12314

namespace Stage7C.Sign80.Lobatto.Band123
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region123.plan := by
  refine Lobatto.complete (m := 14) (ps := cells) outer123 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band123
