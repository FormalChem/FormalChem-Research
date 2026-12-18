import Phase4AAddressBits
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Sort

namespace RefinedBMV.AllNCubic.Interior.Phase4AAddresses

theorem bits_mem (xs : List Nat) (i : Nat) : (bits xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [bits]
  | cons x xs ih =>
    simp only [bits,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_or,Nat.testBit_two_pow,
      Bool.or_eq_true_iff,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

theorem bits_append (a b : List Nat) : bits (a++b) = bits a ||| bits b := by
  induction a with
  | nil => simp [bits]
  | cons x xs ih => simp only [List.cons_append,bits,ih,Nat.or_assoc]

private theorem perm_of_members (xs ref : List Nat) (nd : ref.Nodup)
    (covers : ∀ i ∈ ref, (bits xs).testBit i = true)
    (size : xs.length ≤ ref.length) : xs.Perm ref := by
  have sub := nd.subperm (fun i hi => (bits_mem xs i).mp (covers i hi))
  obtain ⟨ys,perm,inc⟩ := List.subperm_iff.mp sub
  have eq : ref=ys := inc.eq_of_length_le (perm.length_eq.trans_le size)
  rw [eq]
  exact perm.symm

def selected (n mask : Nat) := (List.range n).filter (fun i => mask.testBit i)

theorem perm_selected (xs : List Nat) (n mask : Nat) (cover : bits xs=mask)
    (len : xs.length ≤ (selected n mask).length) : xs.Perm (selected n mask) := by
  apply perm_of_members xs _ (List.nodup_range.filter _) _ len
  intro i hi
  rw [cover]; exact (List.mem_filter.mp hi).2

theorem perm_range (xs : List Nat) (n : Nat) (cover : bits xs=2^n-1)
    (size : xs.length≤n) : xs.Perm (List.range n) := by
  apply perm_of_members xs _ List.nodup_range _ (by simpa using size)
  intro i hi
  simpa [cover,Nat.testBit_two_pow_sub_one] using List.mem_range.mp hi

theorem sorted_congr {xs ys : List Nat} (h : xs.Perm ys) : xs.mergeSort=ys.mergeSort :=
  ((List.mergeSort_perm xs _).trans (h.trans (List.mergeSort_perm ys _).symm)).eq_of_pairwise'
    (List.pairwise_mergeSort' (· ≤ ·) xs) (List.pairwise_mergeSort' (· ≤ ·) ys)

theorem sorted_range {xs : List Nat} {n : Nat} (h : xs.Perm (List.range n)) : xs.mergeSort=List.range n :=
  (sorted_congr h).trans (List.mergeSort_eq_self _ (List.sortedLT_range n).sortedLE.pairwise)

end RefinedBMV.AllNCubic.Interior.Phase4AAddresses
