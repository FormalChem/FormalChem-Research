module

public import FormalChemResearch.PerdewSunFx.GramPacking

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

/-- Divide factorials only on the support of the binomial coefficient. -/
@[expose] def comb (n i : ℕ) :=
  if i ≤ n then n.factorial / (i.factorial * (n-i).factorial) else 0

theorem comb_eq (n i : ℕ) : comb n i = n.choose i := by
  unfold comb
  split
  · exact (Nat.choose_eq_factorial_div_factorial (by assumption)).symm
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

@[expose] def zBase : ℤ := 2^1152
@[expose] def plusZ := (zBase + 1)^2
@[expose] def minusZ := -((zBase - 1)^2)

@[expose] def diagonalTerm (ls : List ℤ) (i j : ℕ) :=
  lane windowBase (j+3) (ls[i]?.getD 0) * (-1)^(i+j) *
    (comb (i+j) i * (i+j+1) * (i+j+2) * (i+j+3) : ℕ)

theorem diagonalTerm_eq (i j : ℕ) (hi : i < 128) (hj : j < 128) :
    diagonalTerm lines128 i j = momentMatrix factors i j := by
  rw [← recover_moment hi hj,diagonalTerm,comb_eq]
  rfl

@[expose] def triangular (ls : List ℤ) (n i : ℕ) : ℤ :=
  if i < 128 && n-i < 128 then diagonalTerm ls i (n-i) else 0

@[expose] def descend (ls : List ℤ) (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | i+1 => minusZ * descend ls n i + triangular ls n i * plusZ^i

theorem descend_eq (ls : List ℤ) (n m : ℕ) :
    descend ls n m =
      ∑ i ∈ range m, triangular ls n i * plusZ^i * minusZ^(m-1-i) := by
  induction m with
  | zero => simp [descend]
  | succ m ih =>
    rw [descend,ih,mul_sum,sum_range_succ]
    simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show m-i = (m-1-i)+1 by omega,pow_succ]
    ring

@[expose] def slab (ls : List ℤ) (n : ℕ) : ℤ :=
  descend ls n (n+1) * plusZ^2 * minusZ^2 * (4*zBase)^(258-(n+4))

@[expose] def slabEntry (i j k : ℕ) :=
  momentMatrix factors i j * plusZ^(i+2) * minusZ^(j+2) *
    (4*zBase)^(258-(i+j+4)) * ((i+j+4).choose (k+1):ℤ)

theorem slab_eq (n k : ℕ) :
    slab lines128 n * (comb (n+4) (k+1):ℤ) =
      ∑ i ∈ range 128, if i ≤ n ∧ n-i < 128 then slabEntry i (n-i) k else 0 := by
  rw [slab,descend_eq,comb_eq]
  simp only [sum_mul,Nat.add_sub_cancel]
  apply sum_congr_of_eq_on_inter
  · intro i hi hu
    simp only [mem_range] at hi hu
    simp [triangular,show ¬i < 128 by omega]
  · intro i hi hu
    simp only [mem_range] at hi hu
    simp [show ¬i ≤ n by omega]
  · intro i hi hu
    simp only [mem_range] at hi hu
    simp only [triangular,hu,decide_true,Bool.true_and,decide_eq_true_eq,
      show i ≤ n by omega,true_and]
    split
    · rename_i h
      rw [diagonalTerm_eq i (n-i) hu h,slabEntry,Nat.add_sub_of_le (by omega : i ≤ n),
        pow_add,pow_add]
      ring
    · simp

@[expose] def diagonals (ls : List ℤ) := (List.range 255).map (slab ls)

@[expose] def aggregate (xs : List ℤ) (k : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 => aggregate xs k n + xs[n]?.getD 0 * (comb (n+4) (k+1):ℤ)

theorem aggregate_eq (k : ℕ) :
    aggregate (diagonals lines128) k 255 =
      ∑ i ∈ range 128, ∑ j ∈ range 128, slabEntry i j k := by
  have aux (m : ℕ) (hm : m ≤ 255) :
      aggregate (diagonals lines128) k m =
        ∑ n ∈ range m, slab lines128 n * (comb (n+4) (k+1):ℤ) := by
    induction m with
    | zero => simp [aggregate]
    | succ n ih =>
      have h : n < (List.range 255).length := by simp; omega
      rw [aggregate,ih (by omega),sum_range_succ]
      simp only [diagonals,List.getElem?_map,List.getElem?_eq_getElem h,List.getElem_range,
        Option.map_some,Option.getD_some]
  rw [aux _ le_rfl]
  simp_rw [slab_eq]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [← sum_filter]
  symm
  refine sum_bij' (fun j _ => i+j) (fun n _ => n-i) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [mem_filter,mem_range] <;> intros <;> first | omega | simp

end FormalChemResearch.PerdewSunFx.D128
