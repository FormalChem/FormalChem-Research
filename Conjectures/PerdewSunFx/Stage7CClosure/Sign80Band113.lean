import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks113
import Stage7CClosure.Sign80Nodes11300
import Stage7CClosure.Sign80Nodes11301
import Stage7CClosure.Sign80Nodes11302
import Stage7CClosure.Sign80Nodes11303
import Stage7CClosure.Sign80Nodes11304
import Stage7CClosure.Sign80Nodes11305
import Stage7CClosure.Sign80Nodes11306
import Stage7CClosure.Sign80Nodes11307
import Stage7CClosure.Sign80Nodes11308
import Stage7CClosure.Sign80Nodes11309
import Stage7CClosure.Sign80Nodes11310
import Stage7CClosure.Sign80Nodes11311
import Stage7CClosure.Sign80Nodes11312
import Stage7CClosure.Sign80Nodes11313
import Stage7CClosure.Sign80Nodes11314

namespace Stage7C.Sign80.Lobatto.Band113
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region113.plan := by
  refine Lobatto.complete (m := 14) (ps := cells) outer113 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band113
