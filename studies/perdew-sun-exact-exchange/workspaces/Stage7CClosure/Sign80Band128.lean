import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks128
import Stage7CClosure.Sign80Nodes12800
import Stage7CClosure.Sign80Nodes12801
import Stage7CClosure.Sign80Nodes12802
import Stage7CClosure.Sign80Nodes12803
import Stage7CClosure.Sign80Nodes12804
import Stage7CClosure.Sign80Nodes12805
import Stage7CClosure.Sign80Nodes12806
import Stage7CClosure.Sign80Nodes12807
import Stage7CClosure.Sign80Nodes12808
import Stage7CClosure.Sign80Nodes12809
import Stage7CClosure.Sign80Nodes12810
import Stage7CClosure.Sign80Nodes12811
import Stage7CClosure.Sign80Nodes12812
import Stage7CClosure.Sign80Nodes12813
import Stage7CClosure.Sign80Nodes12814

namespace Stage7C.Sign80.Lobatto.Band128
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region128.plan := by
  refine Lobatto.complete (m := 14) (ps := cells) outer128 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band128
