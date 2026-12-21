import Stage8Universal.D512.Core.ProfileCheck
import Stage8Universal.D512.Core.LeavesD512_83_0
import Stage8Universal.D512.Core.LeavesD512_83_1
import Stage8Universal.D512.Core.LeavesD512_83_2
import Stage8Universal.D512.Core.LeavesD512_83_3
import Stage8Universal.D512.Core.LeavesD512_83_4
import Stage8Universal.D512.Core.LeavesD512_83_5
import Stage8Universal.D512.Core.LeavesD512_83_6
import Stage8Universal.D512.Core.LeavesD512_83_7
import Stage8Universal.D512.Core.LeavesD512_83_8
import Stage8Universal.D512.Core.LeavesD512_83_9
import Stage8Universal.D512.Core.LeavesD512_83_10
import Stage8Universal.D512.Core.LeavesD512_83_11
import Stage8Universal.D512.Core.LeavesD512_83_12
namespace Stage8Universal.D512.Candidate
open Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

theorem plan83_0 : Plan (treeAt 83 0) (boxAt 83 0) base83_0 := by
  rw [treeAt_row 83 (by decide) 0 (by decide)]
  exact (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.tail _ _) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.coarse _ _)) (.simple _ _)) (.coarse _ _)) (.coarse _ _))

end Stage8Universal.D512.Candidate
