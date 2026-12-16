import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks071
import Stage7CClosure.Sign80Nodes07100
import Stage7CClosure.Sign80Nodes07101
import Stage7CClosure.Sign80Nodes07102
import Stage7CClosure.Sign80Nodes07103
import Stage7CClosure.Sign80Nodes07104
import Stage7CClosure.Sign80Nodes07105
import Stage7CClosure.Sign80Nodes07106
import Stage7CClosure.Sign80Nodes07107
import Stage7CClosure.Sign80Nodes07108
import Stage7CClosure.Sign80Nodes07109
import Stage7CClosure.Sign80Nodes07110
import Stage7CClosure.Sign80Nodes07111
import Stage7CClosure.Sign80Nodes07112
import Stage7CClosure.Sign80Nodes07113
import Stage7CClosure.Sign80Nodes07114

namespace Stage7C.Sign80.Lobatto.Band071
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region071.plan := by
  refine Lobatto.complete (m := 14) (ps := cells) outer071 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band071
