import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks122
import Stage7CClosure.Sign80Nodes12200
import Stage7CClosure.Sign80Nodes12201
import Stage7CClosure.Sign80Nodes12202
import Stage7CClosure.Sign80Nodes12203
import Stage7CClosure.Sign80Nodes12204
import Stage7CClosure.Sign80Nodes12205
import Stage7CClosure.Sign80Nodes12206
import Stage7CClosure.Sign80Nodes12207
import Stage7CClosure.Sign80Nodes12208
import Stage7CClosure.Sign80Nodes12209
import Stage7CClosure.Sign80Nodes12210
import Stage7CClosure.Sign80Nodes12211
import Stage7CClosure.Sign80Nodes12212
import Stage7CClosure.Sign80Nodes12213
import Stage7CClosure.Sign80Nodes12214

namespace Stage7C.Sign80.Lobatto.Band122
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region122.plan := by
  refine Lobatto.complete (m := 14) (ps := cells) outer122 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band122
