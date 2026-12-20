import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks093
import Stage7CClosure.Sign80Nodes09300
import Stage7CClosure.Sign80Nodes09301
import Stage7CClosure.Sign80Nodes09302
import Stage7CClosure.Sign80Nodes09303
import Stage7CClosure.Sign80Nodes09304
import Stage7CClosure.Sign80Nodes09305
import Stage7CClosure.Sign80Nodes09306
import Stage7CClosure.Sign80Nodes09307
import Stage7CClosure.Sign80Nodes09308
import Stage7CClosure.Sign80Nodes09309
import Stage7CClosure.Sign80Nodes09310
import Stage7CClosure.Sign80Nodes09311
import Stage7CClosure.Sign80Nodes09312
import Stage7CClosure.Sign80Nodes09313
import Stage7CClosure.Sign80Nodes09314
import Stage7CClosure.Sign80Nodes09315
import Stage7CClosure.Sign80Nodes09316

namespace Stage7C.Sign80.Lobatto.Band093
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region093.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer093 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band093
