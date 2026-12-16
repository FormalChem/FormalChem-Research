import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks083
import Stage7CClosure.Sign80Nodes08300
import Stage7CClosure.Sign80Nodes08301
import Stage7CClosure.Sign80Nodes08302
import Stage7CClosure.Sign80Nodes08303
import Stage7CClosure.Sign80Nodes08304
import Stage7CClosure.Sign80Nodes08305
import Stage7CClosure.Sign80Nodes08306
import Stage7CClosure.Sign80Nodes08307
import Stage7CClosure.Sign80Nodes08308
import Stage7CClosure.Sign80Nodes08309
import Stage7CClosure.Sign80Nodes08310
import Stage7CClosure.Sign80Nodes08311
import Stage7CClosure.Sign80Nodes08312
import Stage7CClosure.Sign80Nodes08313
import Stage7CClosure.Sign80Nodes08314
import Stage7CClosure.Sign80Nodes08315
import Stage7CClosure.Sign80Nodes08316

namespace Stage7C.Sign80.Lobatto.Band083
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region083.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer083 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band083
