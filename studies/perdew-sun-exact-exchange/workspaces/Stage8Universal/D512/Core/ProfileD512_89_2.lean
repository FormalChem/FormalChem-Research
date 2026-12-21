import Stage8Universal.D512.Core.ProfileCheck
import Stage8Universal.D512.Core.LeavesD512_89_0
import Stage8Universal.D512.Core.LeavesD512_89_1
import Stage8Universal.D512.Core.LeavesD512_89_2
import Stage8Universal.D512.Core.LeavesD512_89_3
import Stage8Universal.D512.Core.LeavesD512_89_4
import Stage8Universal.D512.Core.LeavesD512_89_5
import Stage8Universal.D512.Core.LeavesD512_89_6
import Stage8Universal.D512.Core.LeavesD512_89_7
import Stage8Universal.D512.Core.LeavesD512_89_8
import Stage8Universal.D512.Core.LeavesD512_89_9
import Stage8Universal.D512.Core.LeavesD512_89_10
import Stage8Universal.D512.Core.LeavesD512_89_11
import Stage8Universal.D512.Core.LeavesD512_89_12
namespace Stage8Universal.D512.Candidate
open Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

theorem plan89_2 : Plan (treeAt 89 2) (boxAt 89 2) base89_2 := by
  rw [treeAt_row 89 (by decide) 2 (by decide)]
  exact (.simple _ _)

theorem plan89_3 : Plan (treeAt 89 3) (boxAt 89 3) base89_3 :=
  (.simple _ _)

end Stage8Universal.D512.Candidate
