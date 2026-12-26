module

public import FormalChemResearch.PerdewSunFx.ProjectBlock

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks
open Axis Lanes

@[expose] def preValue (a m : ℤ) := readDot 144 258 m a >>> 66

@[expose] def reduction (ms : List ℤ) (a : ℤ) := ms.map (preValue a)

@[expose] def midWords (ms ys : List ℤ) := ys.map fun a => store true (reduction ms a)

@[expose] def middleCheck (ms ys proposed : List ℤ) :=
  (ys.all fun a => fit (reduction ms a)) && (midWords ms ys == proposed)

@[expose] def midCheck (ms ys proposed : List ℤ) :=
  (ys.all fun a => fit (reduction ms a)) &&
    ((ys.map fun a => store false (reduction ms.reverse a)) == proposed)

theorem midCheck_eq (ms ys proposed : List ℤ) :
    midCheck ms ys proposed = middleCheck ms ys proposed := by
  simp only [midCheck,middleCheck,midWords,store,reduction,List.map_reverse,
    Bool.false_eq_true,↓reduceIte]

end Blocks

end FormalChemResearch.PerdewSunFx.D128
