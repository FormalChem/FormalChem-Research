module

public import FormalChemResearch.PerdewSunFx.WeightCache

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks
open Axis Lanes

@[expose] def valid (xs : List ℤ) :=
  xs.length == 61 && xs.all fun z => decide (z.natAbs ≤ 2^97)

@[expose] def extract (w v : ℤ) := readDot 384 61 v w / (2^21 * (60:ℕ).factorial : ℤ)

@[expose] def powerSet (n : ℕ) (f : ℕ → List ℤ) := (List.range n).map f

@[expose] def compress (xs : List (List ℤ)) := xs.map vector

@[expose] def projectRow (vs : List ℤ) (w : ℤ) := vs.map (extract w)

@[expose] def fit (xs : List ℤ) := xs.all fun v => decide (v.natAbs ≤ 2^65)

@[expose] def store (back : Bool) (xs : List ℤ) :=
  packList 144 (if back then xs.reverse else xs)

@[expose] def panelsOf (back : Bool) (vs : List ℤ) :=
  weights.map fun w => store back (projectRow vs w)

@[expose] def pass (back : Bool) (xs : List (List ℤ)) (out : List ℤ) :=
  let vs := compress xs
  xs.all valid && (weights.all fun w => fit (projectRow vs w)) &&
    (panelsOf back vs == out)

@[expose] def radialRows (p : Edge) := powerSet 130 (coefficients p)
@[expose] def angularRows (q : Edge) := powerSet 258 (imaginary q)

end Blocks

end FormalChemResearch.PerdewSunFx.D128
