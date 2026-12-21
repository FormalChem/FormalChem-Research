import Stage8Universal.D512.Core.ProfileCheck
import Stage8Universal.D512.Core.LeavesD512_94_0
import Stage8Universal.D512.Core.LeavesD512_94_1
import Stage8Universal.D512.Core.LeavesD512_94_2
import Stage8Universal.D512.Core.LeavesD512_94_3
import Stage8Universal.D512.Core.LeavesD512_94_4
import Stage8Universal.D512.Core.LeavesD512_94_5
import Stage8Universal.D512.Core.LeavesD512_94_6
import Stage8Universal.D512.Core.LeavesD512_94_7
import Stage8Universal.D512.Core.LeavesD512_94_8
import Stage8Universal.D512.Core.LeavesD512_94_9
import Stage8Universal.D512.Core.LeavesD512_94_10
import Stage8Universal.D512.Core.LeavesD512_94_11
import Stage8Universal.D512.Core.LeavesD512_94_12
namespace Stage8Universal.D512.Candidate
open Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

theorem plan94_0 : Plan (treeAt 94 0) (boxAt 94 0) base94_0 := by
  rw [treeAt_row 94 (by decide) 0 (by decide)]
  exact (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tail _ _) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.simple _ _))

end Stage8Universal.D512.Candidate
