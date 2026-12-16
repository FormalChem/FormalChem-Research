import Tail131_1Facts
import TailBatch
import Tail131_1E4
import Tail131_1E5
import Tail131_1E6
import Tail131_1E7
import Tail131_1E8
import Tail131_1E9
import Tail131_1E10
import Tail131_1E11
import Tail131_1E12
import Tail131_1E13
import Tail131_1E14
import Tail131_1E15
import Tail131_1E16
import Tail131_1E17
import Tail131_1E18
import Tail131_1E19
import Tail131_1E20
import Tail131_1E21
import Tail131_1E22
import Tail131_1E23
import Tail131_1E24
import Tail131_1E25
import Tail131_1E26
import Tail131_1E27
import Tail131_1E28
import Tail131_1E29
import Tail131_1E30
import Tail131_1E31
import Tail131_1E32
import Tail131_1E33
import Tail131_1E34
import Tail131_1E35
import Tail131_1E36
import Tail131_1E37
import Tail131_1E38
import Tail131_1E39
import Tail131_1E40
import Tail131_1E41
import Tail131_1E42
import Tail131_1E43
import Tail131_1E44
import Tail131_1E45
import Tail131_1E46
import Tail131_1E47
import Tail131_1E48
import Tail131_1E49
import Tail131_1E50
import Tail131_1E51
import Tail131_1E52
import Tail131_1E53
import Tail131_1E54
import Tail131_1E55
import Tail131_1E56
import Tail131_1E57
import Tail131_1E58
import Tail131_1E59
import Tail131_1E60
import Tail131_1E61
import Tail131_1E62
import Tail131_1E63
import Tail131_1E64
import Tail131_1E65
import Tail131_1E66

namespace RefinedBMV.Phase7H.Newton.Sweep.R131_1

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem complete : Closed .second .r131 := by
  have hw := size_ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hw
  exact close_dense (mask:=exceptY 0) rfl row_eq hw.2 grid_ok fits_ok link
    (Range.join (Range.join (Range.join (Range.join (Range.join done4 (Range.join done5 done6)) (Range.join (Range.join done7 done8) (Range.join done9 done10))) (Range.join (Range.join (Range.join done11 done12) (Range.join done13 done14)) (Range.join (Range.join done15 done16) (Range.join done17 done18)))) (Range.join (Range.join (Range.join (Range.join done19 done20) (Range.join done21 done22)) (Range.join (Range.join done23 done24) (Range.join done25 done26))) (Range.join (Range.join (Range.join done27 done28) (Range.join done29 done30)) (Range.join (Range.join done31 done32) (Range.join done33 done34))))) (Range.join (Range.join (Range.join (Range.join (Range.join done35 done36) (Range.join done37 done38)) (Range.join (Range.join done39 done40) (Range.join done41 done42))) (Range.join (Range.join (Range.join done43 done44) (Range.join done45 done46)) (Range.join (Range.join done47 done48) (Range.join done49 done50)))) (Range.join (Range.join (Range.join (Range.join done51 done52) (Range.join done53 done54)) (Range.join (Range.join done55 done56) (Range.join done57 done58))) (Range.join (Range.join (Range.join done59 done60) (Range.join done61 done62)) (Range.join (Range.join done63 done64) (Range.join done65 done66)))))) (by decide +kernel)

end RefinedBMV.Phase7H.Newton.Sweep.R131_1
