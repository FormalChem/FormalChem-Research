import Stage8Universal.D512.Core.ProfileCheck
import Stage8Universal.D512.Core.LeavesD512_84_0
import Stage8Universal.D512.Core.LeavesD512_84_1
import Stage8Universal.D512.Core.LeavesD512_84_2
import Stage8Universal.D512.Core.LeavesD512_84_3
import Stage8Universal.D512.Core.LeavesD512_84_4
import Stage8Universal.D512.Core.LeavesD512_84_5
import Stage8Universal.D512.Core.LeavesD512_84_6
import Stage8Universal.D512.Core.LeavesD512_84_7
import Stage8Universal.D512.Core.LeavesD512_84_8
import Stage8Universal.D512.Core.LeavesD512_84_9
import Stage8Universal.D512.Core.LeavesD512_84_10
import Stage8Universal.D512.Core.LeavesD512_84_11
import Stage8Universal.D512.Core.LeavesD512_84_12
namespace Stage8Universal.D512.Candidate
open Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

theorem plan84_0 : Plan (treeAt 84 0) (boxAt 84 0) base84_0 := by
  rw [treeAt_row 84 (by decide) 0 (by decide)]
  exact (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tail _ _) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.simple _ _)) (.simple _ _)) (.coarse _ _))

end Stage8Universal.D512.Candidate
