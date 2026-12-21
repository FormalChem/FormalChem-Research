import Stage8Universal.D512.Core.ProfileCheck
import Stage8Universal.D512.Core.LeavesD512_82_0
import Stage8Universal.D512.Core.LeavesD512_82_1
import Stage8Universal.D512.Core.LeavesD512_82_2
import Stage8Universal.D512.Core.LeavesD512_82_3
import Stage8Universal.D512.Core.LeavesD512_82_4
import Stage8Universal.D512.Core.LeavesD512_82_5
import Stage8Universal.D512.Core.LeavesD512_82_6
import Stage8Universal.D512.Core.LeavesD512_82_7
import Stage8Universal.D512.Core.LeavesD512_82_8
import Stage8Universal.D512.Core.LeavesD512_82_9
import Stage8Universal.D512.Core.LeavesD512_82_10
import Stage8Universal.D512.Core.LeavesD512_82_11
import Stage8Universal.D512.Core.LeavesD512_82_12
namespace Stage8Universal.D512.Candidate
open Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

theorem plan82_0 : Plan (treeAt 82 0) (boxAt 82 0) base82_0 := by
  rw [treeAt_row 82 (by decide) 0 (by decide)]
  exact (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tail _ _) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _))

end Stage8Universal.D512.Candidate
