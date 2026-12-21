import Stage8Universal.D512.Core.ProfileCheck
import Stage8Universal.D512.Core.LeavesD512_81_0
import Stage8Universal.D512.Core.LeavesD512_81_1
import Stage8Universal.D512.Core.LeavesD512_81_2
import Stage8Universal.D512.Core.LeavesD512_81_3
import Stage8Universal.D512.Core.LeavesD512_81_4
import Stage8Universal.D512.Core.LeavesD512_81_5
import Stage8Universal.D512.Core.LeavesD512_81_6
import Stage8Universal.D512.Core.LeavesD512_81_7
import Stage8Universal.D512.Core.LeavesD512_81_8
import Stage8Universal.D512.Core.LeavesD512_81_9
import Stage8Universal.D512.Core.LeavesD512_81_10
import Stage8Universal.D512.Core.LeavesD512_81_11
import Stage8Universal.D512.Core.LeavesD512_81_12
namespace Stage8Universal.D512.Candidate
open Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

theorem plan81_0 : Plan (treeAt 81 0) (boxAt 81 0) base81_0 := by
  rw [treeAt_row 81 (by decide) 0 (by decide)]
  exact (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tail _ _) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _))

end Stage8Universal.D512.Candidate
