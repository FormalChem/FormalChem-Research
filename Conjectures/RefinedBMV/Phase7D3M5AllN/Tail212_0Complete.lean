import Tail212_0Facts
import TailBatch
import Tail212_0E4
import Tail212_0E5
import Tail212_0E6
import Tail212_0E7
import Tail212_0E8
import Tail212_0E9
import Tail212_0E10
import Tail212_0E11
import Tail212_0E12
import Tail212_0E13
import Tail212_0E14
import Tail212_0E15
import Tail212_0E16
import Tail212_0E17
import Tail212_0E18
import Tail212_0E19
import Tail212_0E20
import Tail212_0E21
import Tail212_0E22
import Tail212_0E23
import Tail212_0E24
import Tail212_0E25
import Tail212_0E26
import Tail212_0E27
import Tail212_0E28
import Tail212_0E29
import Tail212_0E30
import Tail212_0E31
import Tail212_0E32
import Tail212_0E33
import Tail212_0E34
import Tail212_0E35
import Tail212_0E36
import Tail212_0E37
import Tail212_0E38
import Tail212_0E39
import Tail212_0E40
import Tail212_0E41
import Tail212_0E42
import Tail212_0E43
import Tail212_0E44
import Tail212_0E45
import Tail212_0E46
import Tail212_0E47
import Tail212_0E48
import Tail212_0E49
import Tail212_0E50
import Tail212_0E51

namespace RefinedBMV.Phase7H.Newton.Sweep.R212_0

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem complete : Closed .first .r212 := by
  have hw := size_ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hw
  exact close_dense (mask:=exceptY 0) rfl row_eq hw.2 grid_ok fits_ok link
    (Range.join (Range.join (Range.join (Range.join (Range.join done4 (Range.join done5 done6)) (Range.join done7 (Range.join done8 done9))) (Range.join (Range.join done10 (Range.join done11 done12)) (Range.join done13 (Range.join done14 done15)))) (Range.join (Range.join (Range.join done16 (Range.join done17 done18)) (Range.join done19 (Range.join done20 done21))) (Range.join (Range.join done22 (Range.join done23 done24)) (Range.join done25 (Range.join done26 done27))))) (Range.join (Range.join (Range.join (Range.join done28 (Range.join done29 done30)) (Range.join done31 (Range.join done32 done33))) (Range.join (Range.join done34 (Range.join done35 done36)) (Range.join done37 (Range.join done38 done39)))) (Range.join (Range.join (Range.join done40 (Range.join done41 done42)) (Range.join done43 (Range.join done44 done45))) (Range.join (Range.join done46 (Range.join done47 done48)) (Range.join done49 (Range.join done50 done51)))))) (by decide +kernel)

end RefinedBMV.Phase7H.Newton.Sweep.R212_0
