module

public import FormalChemResearch.PerdewSunFx.Diagonal

public import FormalChemResearch.PerdewSunFx.GramCache

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

set_option maxHeartbeats 0 in
@[expose] def slabs128 : List ℤ := diagonals gramCache

set_option maxHeartbeats 0 in
theorem slabs_checked : slabs128 = diagonals gramCache := rfl

@[expose] def fastNumerator (z : ℤ) (j : ℕ) :=
  let s := 2304*(129+j)
  let q := (2*z + (2:ℤ)^s/2) >>> s
  ((q+2^2303)%2^2304 - 2^2303) / (if j = 0 then 2 else 1)

theorem fast_spec (z : ℤ) (j : ℕ) :
    fastNumerator z j =
    lane (zBase^2) (129+j) (2*z) / (if j = 0 then 2 else 1) := by
  unfold fastNumerator lane zBase
  simp only [Int.shiftRight_eq_div_pow,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
  rfl

@[expose] def decodeColumn (z : ℤ) (j : ℕ) : ℤ :=
  2^56 * fastNumerator z j / (divisor:ℤ)

@[expose] def integerColumn (k : ℕ) :=
  (List.range 130).map (decodeColumn (aggregate slabs128 k 255))

end FormalChemResearch.PerdewSunFx.D128
