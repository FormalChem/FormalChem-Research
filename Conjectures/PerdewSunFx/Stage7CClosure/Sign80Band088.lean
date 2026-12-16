import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks088
import Stage7CClosure.Sign80Nodes08800
import Stage7CClosure.Sign80Nodes08801
import Stage7CClosure.Sign80Nodes08802
import Stage7CClosure.Sign80Nodes08803
import Stage7CClosure.Sign80Nodes08804
import Stage7CClosure.Sign80Nodes08805
import Stage7CClosure.Sign80Nodes08806
import Stage7CClosure.Sign80Nodes08807
import Stage7CClosure.Sign80Nodes08808
import Stage7CClosure.Sign80Nodes08809
import Stage7CClosure.Sign80Nodes08810
import Stage7CClosure.Sign80Nodes08811
import Stage7CClosure.Sign80Nodes08812
import Stage7CClosure.Sign80Nodes08813
import Stage7CClosure.Sign80Nodes08814
import Stage7CClosure.Sign80Nodes08815
import Stage7CClosure.Sign80Nodes08816

namespace Stage7C.Sign80.Lobatto.Band088
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region088.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer088 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band088
