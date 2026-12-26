module

public import FormalChemResearch.PerdewSunFx.PackedProduct

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Lanes

@[expose] def smallRow (bits n : ℕ) (a : ℕ → ℤ) :=
  (List.range n).all fun i => decide ((a i).natAbs ≤ 2^bits)

theorem smallRow_bound {bits n : ℕ} {a : ℕ → ℤ} (h : smallRow bits n a = true) :
    ∀ i < n, |a i| ≤ 2^bits := by
  intro i hi
  have he := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simp only [decide_eq_true_eq] at he
  simpa using (show ((a i).natAbs:ℤ) ≤ 2^bits by exact_mod_cast he)

/-- A pair of short vectors takes one integer multiplication. Vectors
outside the certified lane width retain the ordinary sum. -/
@[expose] def contract (bits n : ℕ) (a b : ℕ → ℤ) :=
  let w := bits*2+11
  if smallRow bits n a && smallRow bits n b then
    dot w n (front w n a) (front w n (reverse n b))
  else ∑ i ∈ range n, a i * b i

theorem contract_eq (bits n : ℕ) (hn : 0 < n) (hu : n ≤ 512) (a b : ℕ → ℤ) :
    contract bits n a b = ∑ i ∈ range n, a i*b i := by
  simp only [contract,Bool.and_eq_true]
  split
  · rename_i h
    refine dot_spec (by omega) hn (smallRow_bound h.1) (smallRow_bound h.2) ?_
    rw [pow_add,pow_mul,sq]
    have he : (n:ℤ) ≤ 512 := by exact_mod_cast hu
    have hm := mul_le_mul_of_nonneg_right he (by positivity : (0:ℤ) ≤ 2^bits * 2^bits)
    linarith
  · rfl

end Lanes

end FormalChemResearch.PerdewSunFx.D128
