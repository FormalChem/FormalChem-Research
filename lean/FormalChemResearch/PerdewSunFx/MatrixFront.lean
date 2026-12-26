module

public import FormalChemResearch.PerdewSunFx.BlockSound

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

namespace Blocks

open Lanes

@[expose] def sign (inv : Bool) (k : ℕ) : ℤ := if inv then (-1)^k else 1

@[expose] def entryAt (inv : Bool) (j k : ℕ) :=
  Axis.read (storedColumn k) j * sign inv k

@[expose] def matrixWords (inv : Bool) :=
  (List.range 130).map fun j => front 144 258 (entryAt inv j)

theorem signed_entry (inv : Bool) {j k : ℕ} (hj : j < 130) (hk : k < 258) :
    entryAt inv j k = rounded j k * sign inv k := by
  have e := congrArg (fun x : Option ℤ => x.getD 0) (matrix_read hj hk)
  exact congrArg (· * sign inv k) e

theorem entry_bound (inv : Bool) {j : ℕ} (hj : j < 130) :
    ∀ k < 258, |entryAt inv j k| ≤ 2^65 := by
  intro k hk
  have h := column_checked hk
  rw [testColumn,Bool.and_eq_true] at h
  have he := List.all_eq_true.mp h.2 _ (List.mem_of_getElem? (matrix_read hj hk))
  simp only [decide_eq_true_eq] at he
  have hh : |rounded j k| ≤ 2^65 := by
    simpa using (show ((rounded j k).natAbs:ℤ) ≤ 2^65 by
      exact_mod_cast he.trans (by decide : 10*2^56 ≤ (2:ℕ)^65))
  rw [signed_entry inv hj hk,abs_mul]
  cases inv <;> simpa [sign,abs_pow]

theorem matrix_lookup (inv : Bool) {j : ℕ} (hj : j < 130) :
    (matrixWords inv)[j]? = some (front 144 258 (entryAt inv j)) := by
  have hl : j < (List.range 130).length := by simpa
  rw [matrixWords,List.getElem?_map,List.getElem?_eq_getElem hl,List.getElem_range]
  rfl

end Blocks

end FormalChemResearch.PerdewSunFx.D128
