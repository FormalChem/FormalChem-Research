module

public import FormalChemResearch.PerdewSunFx.ProjectBlock

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks

@[expose] def backward (xs : List (List ℤ)) (out : List ℤ) :=
  let vs := (compress xs).reverse
  xs.all valid && (weights.all fun w => fit (projectRow vs w)) &&
    (panelsOf false vs == out)

theorem backward_eq (xs : List (List ℤ)) (out : List ℤ) :
    backward xs out = pass true xs out := by
  simp only [backward,pass,panelsOf,projectRow,List.map_reverse,fit,List.all_reverse,
    store,↓reduceIte,Bool.false_eq_true]

end Blocks

end FormalChemResearch.PerdewSunFx.D128
