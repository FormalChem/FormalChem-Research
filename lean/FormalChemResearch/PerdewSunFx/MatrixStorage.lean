module

public import FormalChemResearch.PerdewSunFx.MatrixFront

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks
open Lanes

@[expose] def entryWord (inv : Bool) (j k : ℕ) :=
  let w := table128[k]?.getD 0
  ((((w >>> (61*j)) % 2^61:ℕ):ℤ) - 2^60) * sign inv k

@[expose] def arrange (inv : Bool) :=
  (List.range 130).map fun j => front 144 258 (entryWord inv j)

theorem arrange_eq (inv : Bool) : arrange inv = matrixWords inv := by
  unfold arrange matrixWords
  refine List.map_congr_left fun j hj => ?_
  have h : j < (List.range 130).length := by simpa using hj
  unfold front
  congr 1
  refine List.map_congr_left fun k _ => ?_
  rw [entryAt,Axis.read,storedColumn,List.getElem?_map,List.getElem?_eq_getElem h,List.getElem_range]
  rfl

end Blocks

end FormalChemResearch.PerdewSunFx.D128
