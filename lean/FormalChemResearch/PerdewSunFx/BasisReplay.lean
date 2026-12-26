module

public import FormalChemResearch.PerdewSunFx.BasisLanes

meta import FormalChemResearch.PerdewSunFx.BasisLanes
meta import FormalChemResearch.PerdewSunFx.PackedProduct
meta import Mathlib.Tactic.Eval

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks
open Lanes

@[expose] def packedBasis :=
  (List.range 61).map fun i => front 384 61 (reverse 61 (fastBasis i))

@[expose] def boundedBasis :=
  (List.range 61).all fun i => smallRow 274 61 (fastBasis i)

@[expose] def preparedWeights : List ℤ := eval% (List.range 61).map (fun i => Lanes.front 384 61 (Lanes.reverse 61 (fastBasis i)))

set_option maxHeartbeats 0 in
theorem prepared_ok : preparedWeights = packedBasis ∧ boundedBasis = true := by decide +kernel

theorem basis_equal : preparedWeights = basisData ∧ fitsBasis = true := by
  constructor
  · rw [prepared_ok.1,packedBasis,basisData]
    refine List.map_congr_left fun i hi => ?_
    have hh := Nat.le_of_lt_succ (List.mem_range.mp hi)
    unfold front
    congr 1
    exact List.map_congr_left fun k _ => fastBasis_eq hh (by omega : 61-1-k < 61)
  · apply List.all_eq_true.mpr
    intro i hi
    have h := List.all_eq_true.mp prepared_ok.2 i hi
    apply List.all_eq_true.mpr
    intro j hj
    have e := List.all_eq_true.mp h j hj
    rw [fastBasis_eq (Nat.le_of_lt_succ (List.mem_range.mp hi)) (List.mem_range.mp hj)] at e
    exact e

end Blocks

end FormalChemResearch.PerdewSunFx.D128
