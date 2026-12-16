import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks079
import Stage7CClosure.Sign80Nodes07900
import Stage7CClosure.Sign80Nodes07901
import Stage7CClosure.Sign80Nodes07902
import Stage7CClosure.Sign80Nodes07903
import Stage7CClosure.Sign80Nodes07904
import Stage7CClosure.Sign80Nodes07905
import Stage7CClosure.Sign80Nodes07906
import Stage7CClosure.Sign80Nodes07907
import Stage7CClosure.Sign80Nodes07908
import Stage7CClosure.Sign80Nodes07909
import Stage7CClosure.Sign80Nodes07910
import Stage7CClosure.Sign80Nodes07911
import Stage7CClosure.Sign80Nodes07912
import Stage7CClosure.Sign80Nodes07913
import Stage7CClosure.Sign80Nodes07914
import Stage7CClosure.Sign80Nodes07915
import Stage7CClosure.Sign80Nodes07916

namespace Stage7C.Sign80.Lobatto.Band079
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region079.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer079 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band079
