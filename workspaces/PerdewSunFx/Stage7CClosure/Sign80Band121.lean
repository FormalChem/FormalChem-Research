import Stage7CClosure.Sign80
import Stage7CClosure.Sign80Checks121
import Stage7CClosure.Sign80Nodes12100
import Stage7CClosure.Sign80Nodes12101
import Stage7CClosure.Sign80Nodes12102
import Stage7CClosure.Sign80Nodes12103
import Stage7CClosure.Sign80Nodes12104
import Stage7CClosure.Sign80Nodes12105
import Stage7CClosure.Sign80Nodes12106
import Stage7CClosure.Sign80Nodes12107
import Stage7CClosure.Sign80Nodes12108
import Stage7CClosure.Sign80Nodes12109
import Stage7CClosure.Sign80Nodes12110
import Stage7CClosure.Sign80Nodes12111
import Stage7CClosure.Sign80Nodes12112
import Stage7CClosure.Sign80Nodes12113
import Stage7CClosure.Sign80Nodes12114

namespace Stage7C.Sign80.Lobatto.Band121
open Phase Sign
set_option maxHeartbeats 240000000
set_option maxRecDepth 65536

theorem solved : Complete region121.plan := by
  refine Lobatto.complete (m := 14) (ps := cells) outer121 (by rfl) (by decide) (by decide) checked ?_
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

end Stage7C.Sign80.Lobatto.Band121
