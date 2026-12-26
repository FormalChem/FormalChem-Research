module

public import FormalChemResearch.PerdewSunFx.BlockRoot

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks
open Partition

@[expose] def plain (p q : Edge) (inv : Bool) (xs ys : List ℤ) :=
  entryCheck (baseGrid p q inv (blockGrid xs ys)) 0

theorem plain_sound {p q : Edge} {inv : Bool} {xs ys : List ℤ}
    (hx : Correct 130 false (radialPanel p) xs)
    (hy : Correct 130 true (pre (Axis.columns inv q)) ys)
    (ok : plain p q inv xs ys = true) (k : ℕ) :
    signs inv (.terminal k) (root p q) (baseGrid p q inv (gridEntry p q inv)) := by
  have he := entry_transfer hx hy (m:=0) ok
  intro _
  apply sign_of_entries
  intro i hi j hj
  have h := List.all_eq_true.mp (List.all_eq_true.mp he i (List.mem_range.mpr (by omega)))
    j (List.mem_range.mpr (by omega))
  simpa only [add_zero,decide_eq_true_eq] using h

end Blocks

end FormalChemResearch.PerdewSunFx.D128
