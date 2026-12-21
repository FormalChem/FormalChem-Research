import Stage8Universal.D512.Core.ProfileCheck
import Stage8Universal.D512.Core.LeavesD512_85_0
import Stage8Universal.D512.Core.LeavesD512_85_1
import Stage8Universal.D512.Core.LeavesD512_85_2
import Stage8Universal.D512.Core.LeavesD512_85_3
import Stage8Universal.D512.Core.LeavesD512_85_4
import Stage8Universal.D512.Core.LeavesD512_85_5
import Stage8Universal.D512.Core.LeavesD512_85_6
import Stage8Universal.D512.Core.LeavesD512_85_7
import Stage8Universal.D512.Core.LeavesD512_85_8
import Stage8Universal.D512.Core.LeavesD512_85_9
import Stage8Universal.D512.Core.LeavesD512_85_10
import Stage8Universal.D512.Core.LeavesD512_85_11
import Stage8Universal.D512.Core.LeavesD512_85_12
namespace Stage8Universal.D512.Candidate
open Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

theorem plan85_0 : Plan (treeAt 85 0) (boxAt 85 0) base85_0 := by
  rw [treeAt_row 85 (by decide) 0 (by decide)]
  exact (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tail _ _) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.simple _ _)) (.simple _ _)) (.simple _ _)) (.coarse _ _))

end Stage8Universal.D512.Candidate
