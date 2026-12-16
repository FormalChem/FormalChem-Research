import TailBatch
import Tail122_0X0
import Tail122_0X1
import Tail122_0X2
import Tail122_0X3
import Tail122_0X4
import Tail122_0X5
import Tail122_0X6
import Tail122_0X7
import Tail122_0X8
import Tail122_0X9
import Tail122_0X10
import Tail122_0X11
import Tail122_0X12
import Tail122_0X13
import Tail122_0X14
import Tail122_0X15
import Tail122_0X16
import Tail122_0X17
import Tail122_0X18
import Tail122_0X19

namespace RefinedBMV.Phase7H.Newton.Sweep.R122_0

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

noncomputable def lines : Lines := [(0,p0), (1,p1), (2,p2), (3,p3), (4,p4), (5,p5), (6,p6), (7,p7), (8,p8), (9,p9), (10,p10), (12,p11), (13,p12), (14,p13), (15,p14), (18,p15), (19,p16), (20,p17), (24,p18), (25,p19)]

theorem link : Link fmt.base xs table lines :=
  .cons ⟨rfl,row0⟩ <|
  .cons ⟨rfl,row1⟩ <|
  .cons ⟨rfl,row2⟩ <|
  .cons ⟨rfl,row3⟩ <|
  .cons ⟨rfl,row4⟩ <|
  .cons ⟨rfl,row5⟩ <|
  .cons ⟨rfl,row6⟩ <|
  .cons ⟨rfl,row7⟩ <|
  .cons ⟨rfl,row8⟩ <|
  .cons ⟨rfl,row9⟩ <|
  .cons ⟨rfl,row10⟩ <|
  .cons ⟨rfl,row11⟩ <|
  .cons ⟨rfl,row12⟩ <|
  .cons ⟨rfl,row13⟩ <|
  .cons ⟨rfl,row14⟩ <|
  .cons ⟨rfl,row15⟩ <|
  .cons ⟨rfl,row16⟩ <|
  .cons ⟨rfl,row17⟩ <|
  .cons ⟨rfl,row18⟩ <|
  .cons ⟨rfl,row19⟩ <|
  .nil

theorem fits_ok : fitsY fmt.base ys table = true := by decide +kernel

end RefinedBMV.Phase7H.Newton.Sweep.R122_0
