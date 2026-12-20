import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks072
import Stage7CClosure.Sign80Nodes07200
import Stage7CClosure.Sign80Nodes07201
import Stage7CClosure.Sign80Nodes07202
import Stage7CClosure.Sign80Nodes07203
import Stage7CClosure.Sign80Nodes07204
import Stage7CClosure.Sign80Nodes07205
import Stage7CClosure.Sign80Nodes07206
import Stage7CClosure.Sign80Nodes07207
import Stage7CClosure.Sign80Nodes07208
import Stage7CClosure.Sign80Nodes07209
import Stage7CClosure.Sign80Nodes07210
import Stage7CClosure.Sign80Nodes07211
import Stage7CClosure.Sign80Nodes07212
import Stage7CClosure.Sign80Nodes07213
import Stage7CClosure.Sign80Nodes07214

namespace Stage7C.Sign80.Lobatto.Band072
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region072.plan := by
  refine Lobatto.complete (m := 14) (ps := cells) outer072 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band072
