import Stage8Universal.D512.Core.Chunks
import Stage8Universal.D512.Core.PackedB

namespace Stage8Universal.D512
open Lean Core

macro "lineData " i:num : term => do
  intTerm (gramLine 1344 i.getNat packedB)

end Stage8Universal.D512
