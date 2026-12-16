import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks087
import Stage7CClosure.Sign80Nodes08700
import Stage7CClosure.Sign80Nodes08701
import Stage7CClosure.Sign80Nodes08702
import Stage7CClosure.Sign80Nodes08703
import Stage7CClosure.Sign80Nodes08704
import Stage7CClosure.Sign80Nodes08705
import Stage7CClosure.Sign80Nodes08706
import Stage7CClosure.Sign80Nodes08707
import Stage7CClosure.Sign80Nodes08708
import Stage7CClosure.Sign80Nodes08709
import Stage7CClosure.Sign80Nodes08710
import Stage7CClosure.Sign80Nodes08711
import Stage7CClosure.Sign80Nodes08712
import Stage7CClosure.Sign80Nodes08713
import Stage7CClosure.Sign80Nodes08714
import Stage7CClosure.Sign80Nodes08715
import Stage7CClosure.Sign80Nodes08716

namespace Stage7C.Sign80.Lobatto.Band087
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region087.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer087 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band087
