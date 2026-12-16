import Stage7CClosure.GeneralWindows041000
import Stage7CClosure.GeneralWindows041001
import Stage7CClosure.GeneralWindows041002
import Stage7CClosure.GeneralWindows041003
import Stage7CClosure.GeneralWindows041004
import Stage7CClosure.GeneralWindows041005
import Stage7CClosure.GeneralWindows041006

namespace Stage7C.General
open Factored
set_option maxHeartbeats 180000000
set_option maxRecDepth 32768

def part041_0080 : Part table041 := (10290025792, 331349683689436630256845, 962, .inr (window041_004, 82123))

theorem part041_0080_ok : check table041 1286665359231652842519153753456640 1489489455268169546758626266316800 8947848512 3405261188663221591 part041_0080 = true := by
  decide +kernel

def part041_0081 : Part table041 := (11632203072, 245399334655743007653888, 996, .inr (window041_004, 82123))

theorem part041_0081_ok : check table041 1286665359231652842519153753456640 1489489455268169546758626266316800 10290025792 3916134534370633047 part041_0081 = true := by
  decide +kernel

end Stage7C.General
