import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks078
import Stage7CClosure.Sign80Nodes07800
import Stage7CClosure.Sign80Nodes07801
import Stage7CClosure.Sign80Nodes07802
import Stage7CClosure.Sign80Nodes07803
import Stage7CClosure.Sign80Nodes07804
import Stage7CClosure.Sign80Nodes07805
import Stage7CClosure.Sign80Nodes07806
import Stage7CClosure.Sign80Nodes07807
import Stage7CClosure.Sign80Nodes07808
import Stage7CClosure.Sign80Nodes07809
import Stage7CClosure.Sign80Nodes07810
import Stage7CClosure.Sign80Nodes07811
import Stage7CClosure.Sign80Nodes07812
import Stage7CClosure.Sign80Nodes07813
import Stage7CClosure.Sign80Nodes07814
import Stage7CClosure.Sign80Nodes07815
import Stage7CClosure.Sign80Nodes07816

namespace Stage7C.Sign80.Lobatto.Band078
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region078.plan := by
  refine Lobatto.complete (m := 16) (ps := cells) outer078 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band078
