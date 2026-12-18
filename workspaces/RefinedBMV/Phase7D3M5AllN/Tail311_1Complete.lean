import Tail311_1Facts
import TailBatch
import Tail311_1E4
import Tail311_1E5
import Tail311_1E6
import Tail311_1E7
import Tail311_1E8
import Tail311_1E9
import Tail311_1E10
import Tail311_1E11
import Tail311_1E12
import Tail311_1E13
import Tail311_1E14
import Tail311_1E15
import Tail311_1E16
import Tail311_1E17
import Tail311_1E18
import Tail311_1E19
import Tail311_1E20
import Tail311_1E21
import Tail311_1E22
import Tail311_1E23
import Tail311_1E24
import Tail311_1E25
import Tail311_1E26
import Tail311_1E27
import Tail311_1E28
import Tail311_1E29
import Tail311_1E30
import Tail311_1E31
import Tail311_1E32
import Tail311_1E33
import Tail311_1E34
import Tail311_1E35
import Tail311_1E36
import Tail311_1E37

namespace RefinedBMV.Phase7H.Newton.Sweep.R311_1

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem complete : Closed .second .r311 := by
  have hw := size_ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hw
  exact close_dense (mask:=exceptY 0) rfl row_eq hw.2 grid_ok fits_ok link
    (Range.join (Range.join (Range.join (Range.join (Range.join done4 done5) (Range.join done6 done7)) (Range.join (Range.join done8 done9) (Range.join done10 done11))) (Range.join (Range.join (Range.join done12 done13) (Range.join done14 done15)) (Range.join (Range.join done16 done17) (Range.join done18 (Range.join done19 done20))))) (Range.join (Range.join (Range.join (Range.join done21 done22) (Range.join done23 done24)) (Range.join (Range.join done25 done26) (Range.join done27 done28))) (Range.join (Range.join (Range.join done29 done30) (Range.join done31 done32)) (Range.join (Range.join done33 done34) (Range.join done35 (Range.join done36 done37)))))) (by decide +kernel)

end RefinedBMV.Phase7H.Newton.Sweep.R311_1
