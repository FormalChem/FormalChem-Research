import Stage8Universal.D512.Core.Fast
import Stage8Universal.D512.Core.Params
import Stage8Universal.D512.Core.PackedB0
import Stage8Universal.D512.Core.PackedB1
import Stage8Universal.D512.Core.PackedB2
import Stage8Universal.D512.Core.PackedB3
import Stage8Universal.D512.Core.PackedB4
import Stage8Universal.D512.Core.PackedB5

namespace Stage8Universal.D512
open Core
def packedB : List (Int × Int) := packedB0 ++ packedB1 ++ packedB2 ++ packedB3 ++ packedB4 ++ packedB5
end Stage8Universal.D512
