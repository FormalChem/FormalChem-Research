import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks096
import Stage7CClosure.Sign80Nodes09600
import Stage7CClosure.Sign80Nodes09601
import Stage7CClosure.Sign80Nodes09602
import Stage7CClosure.Sign80Nodes09603
import Stage7CClosure.Sign80Nodes09604
import Stage7CClosure.Sign80Nodes09605
import Stage7CClosure.Sign80Nodes09606
import Stage7CClosure.Sign80Nodes09607
import Stage7CClosure.Sign80Nodes09608
import Stage7CClosure.Sign80Nodes09609
import Stage7CClosure.Sign80Nodes09610
import Stage7CClosure.Sign80Nodes09611
import Stage7CClosure.Sign80Nodes09612
import Stage7CClosure.Sign80Nodes09613
import Stage7CClosure.Sign80Nodes09614
import Stage7CClosure.Sign80Nodes09615
import Stage7CClosure.Sign80Nodes09616

namespace Stage7C.Sign80.Lobatto.Band096
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region096.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer096 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band096
