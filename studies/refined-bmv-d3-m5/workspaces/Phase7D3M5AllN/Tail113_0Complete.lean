import Tail113_0Facts
import TailBatch
import Tail113_0E4
import Tail113_0E5
import Tail113_0E6
import Tail113_0E7
import Tail113_0E8
import Tail113_0E9
import Tail113_0E10
import Tail113_0E11
import Tail113_0E12
import Tail113_0E13
import Tail113_0E14
import Tail113_0E15
import Tail113_0E16
import Tail113_0E17
import Tail113_0E18
import Tail113_0E19
import Tail113_0E20
import Tail113_0E21
import Tail113_0E22
import Tail113_0E23
import Tail113_0E24
import Tail113_0E25
import Tail113_0E26
import Tail113_0E27
import Tail113_0E28
import Tail113_0E29
import Tail113_0E30
import Tail113_0E31
import Tail113_0E32
import Tail113_0E33
import Tail113_0E34
import Tail113_0E35
import Tail113_0E36
import Tail113_0E37
import Tail113_0E38
import Tail113_0E39
import Tail113_0E40
import Tail113_0E41
import Tail113_0E42
import Tail113_0E43
import Tail113_0E44
import Tail113_0E45
import Tail113_0E46
import Tail113_0E47
import Tail113_0E48
import Tail113_0E49
import Tail113_0E50
import Tail113_0E51
import Tail113_0E52
import Tail113_0E53
import Tail113_0E54
import Tail113_0E55
import Tail113_0E56
import Tail113_0E57
import Tail113_0E58
import Tail113_0E59
import Tail113_0E60
import Tail113_0E61
import Tail113_0E62
import Tail113_0E63
import Tail113_0E64
import Tail113_0E65
import Tail113_0E66

namespace RefinedBMV.Phase7H.Newton.Sweep.R113_0

set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem complete : Closed .first .r113 := by
  have hw := size_ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hw
  exact close_dense (mask:=exceptY 0) rfl row_eq hw.2 grid_ok fits_ok link
    (Range.join (Range.join (Range.join (Range.join (Range.join done4 (Range.join done5 done6)) (Range.join (Range.join done7 done8) (Range.join done9 done10))) (Range.join (Range.join (Range.join done11 done12) (Range.join done13 done14)) (Range.join (Range.join done15 done16) (Range.join done17 done18)))) (Range.join (Range.join (Range.join (Range.join done19 done20) (Range.join done21 done22)) (Range.join (Range.join done23 done24) (Range.join done25 done26))) (Range.join (Range.join (Range.join done27 done28) (Range.join done29 done30)) (Range.join (Range.join done31 done32) (Range.join done33 done34))))) (Range.join (Range.join (Range.join (Range.join (Range.join done35 done36) (Range.join done37 done38)) (Range.join (Range.join done39 done40) (Range.join done41 done42))) (Range.join (Range.join (Range.join done43 done44) (Range.join done45 done46)) (Range.join (Range.join done47 done48) (Range.join done49 done50)))) (Range.join (Range.join (Range.join (Range.join done51 done52) (Range.join done53 done54)) (Range.join (Range.join done55 done56) (Range.join done57 done58))) (Range.join (Range.join (Range.join done59 done60) (Range.join done61 done62)) (Range.join (Range.join done63 done64) (Range.join done65 done66)))))) (by decide +kernel)

end RefinedBMV.Phase7H.Newton.Sweep.R113_0
