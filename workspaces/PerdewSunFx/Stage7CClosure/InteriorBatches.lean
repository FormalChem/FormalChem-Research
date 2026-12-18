import Stage7CClosure.InteriorBatch000
import Stage7CClosure.InteriorBatch002
import Stage7CClosure.InteriorBatch004
import Stage7CClosure.InteriorBatch006
import Stage7CClosure.InteriorBatch008
import Stage7CClosure.InteriorBatch010
import Stage7CClosure.InteriorBatch012
import Stage7CClosure.InteriorBatch014
import Stage7CClosure.InteriorBatch016
import Stage7CClosure.InteriorBatch018
import Stage7CClosure.InteriorBatch020
import Stage7CClosure.InteriorBatch022
import Stage7CClosure.InteriorBatch024
import Stage7CClosure.InteriorBatch026
import Stage7CClosure.InteriorBatch028
import Stage7CClosure.InteriorBatch030
import Stage7CClosure.InteriorBatch032
import Stage7CClosure.InteriorBatch034
import Stage7CClosure.InteriorBatch036
import Stage7CClosure.InteriorBatch038
import Stage7CClosure.InteriorBatch040
import Stage7CClosure.InteriorBatch042
import Stage7CClosure.InteriorBatch044
import Stage7CClosure.InteriorBatch046
import Stage7CClosure.InteriorBatch048
import Stage7CClosure.InteriorBatch050
import Stage7CClosure.InteriorBatch055
import Stage7CClosure.InteriorBatch060
import Stage7CClosure.InteriorBatch070
import Stage7CClosure.InteriorBatch080
import Stage7CClosure.InteriorBatch090
import Stage7CClosure.InteriorBatch100
import Stage7CClosure.InteriorBatch110
import Stage7CClosure.InteriorBatch120
import Stage7CClosure.InteriorBatch130
import Stage7CClosure.Cover

namespace Stage7C.Dyad

def checkedRows : List (Strip × Nat) :=
  batch000 ++ batch002 ++ batch004 ++ batch006 ++ batch008 ++ batch010 ++ batch012 ++ batch014 ++ batch016 ++ batch018 ++ batch020 ++ batch022 ++ batch024 ++ batch026 ++ batch028 ++ batch030 ++ batch032 ++ batch034 ++ batch036 ++ batch038 ++ batch040 ++ batch042 ++ batch044 ++ batch046 ++ batch048 ++ batch050 ++ batch055 ++ batch060 ++ batch070 ++ batch080 ++ batch090 ++ batch100 ++ batch110 ++ batch120 ++ batch130

set_option maxRecDepth 16384 in
theorem same_rows : checkedRows.map Prod.fst = strips := by rfl

theorem checked : checkedRows.all checkRow = true :=
  concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (concat (batch000_ok) batch002_ok) batch004_ok) batch006_ok) batch008_ok) batch010_ok) batch012_ok) batch014_ok) batch016_ok) batch018_ok) batch020_ok) batch022_ok) batch024_ok) batch026_ok) batch028_ok) batch030_ok) batch032_ok) batch034_ok) batch036_ok) batch038_ok) batch040_ok) batch042_ok) batch044_ok) batch046_ok) batch048_ok) batch050_ok) batch055_ok) batch060_ok) batch070_ok) batch080_ok) batch090_ok) batch100_ok) batch110_ok) batch120_ok) batch130_ok

end Stage7C.Dyad
