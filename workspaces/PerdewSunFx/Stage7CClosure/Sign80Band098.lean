import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks098
import Stage7CClosure.Sign80Nodes09800
import Stage7CClosure.Sign80Nodes09801
import Stage7CClosure.Sign80Nodes09802
import Stage7CClosure.Sign80Nodes09803
import Stage7CClosure.Sign80Nodes09804
import Stage7CClosure.Sign80Nodes09805
import Stage7CClosure.Sign80Nodes09806
import Stage7CClosure.Sign80Nodes09807
import Stage7CClosure.Sign80Nodes09808
import Stage7CClosure.Sign80Nodes09809
import Stage7CClosure.Sign80Nodes09810
import Stage7CClosure.Sign80Nodes09811
import Stage7CClosure.Sign80Nodes09812
import Stage7CClosure.Sign80Nodes09813
import Stage7CClosure.Sign80Nodes09814
import Stage7CClosure.Sign80Nodes09815
import Stage7CClosure.Sign80Nodes09816

namespace Stage7C.Sign80.Lobatto.Band098
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region098.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer098 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band098
