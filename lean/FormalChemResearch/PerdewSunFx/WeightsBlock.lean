module

public import FormalChemResearch.PerdewSunFx.GridComputation

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks
open Axis Lanes

@[expose] def basisData := (List.range 61).map fun i =>
  front 384 61 (reverse 61 (fastWeight i))

@[expose] def fitsBasis := (List.range 61).all fun i => smallRow 274 61 (fastWeight i)

@[expose] def readDot (bits n : ℕ) (x y : ℤ) :=
  let v := (2:ℤ)^bits
  let r := bits*(n-1)
  (((x*y+(2:ℤ)^r/2) >>> r) + v/2)%v-v/2

theorem readDot_spec (bits n : ℕ) (x y : ℤ) :
    readDot bits n x y = dot bits n x y := by
  simp only [readDot,dot,lane,Int.shiftRight_eq_div_pow,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]

@[expose] def vector (xs : List ℤ) := packList 384 xs

theorem vector_eq {xs : List ℤ} (h : xs.length = 61) :
    vector xs = front 384 61 (Axis.read xs) := by
  rw [vector,pack_spec,front_eq,h]
  rfl

end Blocks

end FormalChemResearch.PerdewSunFx.D128
