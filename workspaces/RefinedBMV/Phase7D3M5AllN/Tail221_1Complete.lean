import Tail221_1Facts
import TailBatch
import Tail221_1E4
import Tail221_1E5
import Tail221_1E6
import Tail221_1E7
import Tail221_1E8
import Tail221_1E9
import Tail221_1E10
import Tail221_1E11
import Tail221_1E12
import Tail221_1E13
import Tail221_1E14
import Tail221_1E15
import Tail221_1E16
import Tail221_1E17
import Tail221_1E18
import Tail221_1E19
import Tail221_1E20
import Tail221_1E21
import Tail221_1E22
import Tail221_1E23
import Tail221_1E24
import Tail221_1E25
import Tail221_1E26
import Tail221_1E27
import Tail221_1E28
import Tail221_1E29
import Tail221_1E30
import Tail221_1E31
import Tail221_1E32
import Tail221_1E33
import Tail221_1E34
import Tail221_1E35
import Tail221_1E36
import Tail221_1E37
import Tail221_1E38
import Tail221_1E39
import Tail221_1E40
import Tail221_1E41
import Tail221_1E42
import Tail221_1E43
import Tail221_1E44
import Tail221_1E45
import Tail221_1E46
import Tail221_1E47
import Tail221_1E48
import Tail221_1E49
import Tail221_1E50
import Tail221_1E51

namespace RefinedBMV.Phase7H.Newton.Sweep.R221_1

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem complete : Closed .second .r221 := by
  have hw := size_ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hw
  exact close_dense (mask:=exceptY 0) rfl row_eq hw.2 grid_ok fits_ok link
    (Range.join (Range.join (Range.join (Range.join (Range.join done4 (Range.join done5 done6)) (Range.join done7 (Range.join done8 done9))) (Range.join (Range.join done10 (Range.join done11 done12)) (Range.join done13 (Range.join done14 done15)))) (Range.join (Range.join (Range.join done16 (Range.join done17 done18)) (Range.join done19 (Range.join done20 done21))) (Range.join (Range.join done22 (Range.join done23 done24)) (Range.join done25 (Range.join done26 done27))))) (Range.join (Range.join (Range.join (Range.join done28 (Range.join done29 done30)) (Range.join done31 (Range.join done32 done33))) (Range.join (Range.join done34 (Range.join done35 done36)) (Range.join done37 (Range.join done38 done39)))) (Range.join (Range.join (Range.join done40 (Range.join done41 done42)) (Range.join done43 (Range.join done44 done45))) (Range.join (Range.join done46 (Range.join done47 done48)) (Range.join done49 (Range.join done50 done51)))))) (by decide +kernel)

end RefinedBMV.Phase7H.Newton.Sweep.R221_1
