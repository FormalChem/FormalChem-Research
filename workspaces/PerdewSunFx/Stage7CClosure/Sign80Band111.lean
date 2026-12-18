import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks111
import Stage7CClosure.Sign80Nodes11100
import Stage7CClosure.Sign80Nodes11101
import Stage7CClosure.Sign80Nodes11102
import Stage7CClosure.Sign80Nodes11103
import Stage7CClosure.Sign80Nodes11104
import Stage7CClosure.Sign80Nodes11105
import Stage7CClosure.Sign80Nodes11106
import Stage7CClosure.Sign80Nodes11107
import Stage7CClosure.Sign80Nodes11108
import Stage7CClosure.Sign80Nodes11109
import Stage7CClosure.Sign80Nodes11110
import Stage7CClosure.Sign80Nodes11111
import Stage7CClosure.Sign80Nodes11112
import Stage7CClosure.Sign80Nodes11113
import Stage7CClosure.Sign80Nodes11114
import Stage7CClosure.Sign80Nodes11115
import Stage7CClosure.Sign80Nodes11116

namespace Stage7C.Sign80.Lobatto.Band111
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region111.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer111 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band111
