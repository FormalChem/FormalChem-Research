import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks074
import Stage7CClosure.Sign80Nodes07400
import Stage7CClosure.Sign80Nodes07401
import Stage7CClosure.Sign80Nodes07402
import Stage7CClosure.Sign80Nodes07403
import Stage7CClosure.Sign80Nodes07404
import Stage7CClosure.Sign80Nodes07405
import Stage7CClosure.Sign80Nodes07406
import Stage7CClosure.Sign80Nodes07407
import Stage7CClosure.Sign80Nodes07408
import Stage7CClosure.Sign80Nodes07409
import Stage7CClosure.Sign80Nodes07410
import Stage7CClosure.Sign80Nodes07411
import Stage7CClosure.Sign80Nodes07412

namespace Stage7C.Sign80.Lobatto.Band074
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region074.plan := by
  refine Lobatto.complete (m := 12) (ps := cells) outer074 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band074
