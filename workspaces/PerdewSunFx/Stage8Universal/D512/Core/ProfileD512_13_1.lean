import Stage8Universal.D512.Core.ProfileCheck
import Stage8Universal.D512.Core.LeavesD512_13_0
import Stage8Universal.D512.Core.LeavesD512_13_1
import Stage8Universal.D512.Core.LeavesD512_13_2
import Stage8Universal.D512.Core.LeavesD512_13_3
import Stage8Universal.D512.Core.LeavesD512_13_4
import Stage8Universal.D512.Core.LeavesD512_13_5
import Stage8Universal.D512.Core.LeavesD512_13_6
import Stage8Universal.D512.Core.LeavesD512_13_7
import Stage8Universal.D512.Core.LeavesD512_13_8
import Stage8Universal.D512.Core.LeavesD512_13_9
import Stage8Universal.D512.Core.LeavesD512_13_10
import Stage8Universal.D512.Core.LeavesD512_13_11
import Stage8Universal.D512.Core.LeavesD512_13_12
namespace Stage8Universal.D512.Candidate
open Stage8Universal.D512
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 15000000
set_option Elab.async false

theorem pr13_193_0 : Plan (.leaf .profile) (boxAt 13 193) base13_193 :=
  .profile ⟨1200569980,1232163927,554237560363610328590385676288,557582191689976286166686629888,542338174814864516936078721024,497385587376324272157448208384,486801717103908006809663700992,521480458907195858186462560256⟩ ⟨758254724,789848670,335502134075227530866613813248,366352173182268614807337828352,253557004618253466008262017024,533871941316437269848375951360,321463114062313967998736531456,332191198269884158973646471168⟩ (by decide +kernel)
theorem plan13_193 : Plan (treeAt 13 193) (boxAt 13 193) base13_193 := by
  rw [treeAt_row 13 (by decide) 193 (by decide)]
  exact pr13_193_0

end Stage8Universal.D512.Candidate
