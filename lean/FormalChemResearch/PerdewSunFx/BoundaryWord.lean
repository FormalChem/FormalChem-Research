module

public import FormalChemResearch.PerdewSunFx.LongWord


public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 300000

namespace Replay
open Blocks Partition

@[expose] def degree (axis : Bool) : ℕ := if axis then 61 else 62
@[expose] def stride (axis : Bool) : ℕ := if axis then 1 else 62
@[expose] def index (axis : Bool) (j i : ℕ) := if axis then 62*j+i else 62*i+j

@[expose] def originMask (axis : Bool) : ℕ :=
  if axis then (2^64-1)*((2^(64*3906)-1)/(2^(64*62)-1)) else 2^(64*62)-1

@[expose] def move (axis : Bool) (src dst w : ℕ) :=
  (((w >>> (64*(stride axis*src))) &&& originMask axis) <<< (64*(stride axis*dst)))

theorem read_move_up (w s k : ℕ) : read64 (w <<< (64*s)) k =
    if s ≤ k then read64 w (k-s) else 0 := by
  rw [read_form,Nat.shiftLeft_eq,pow_mul]
  by_cases h : s ≤ k
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [ite_eq_left h,pow_add,Nat.add_sub_cancel_left,← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel _ (by positivity),read_form]
  · rw [ite_eq_right h]
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ s by omega)
    rw [hn,pow_add,pow_succ,show w*((2^64)^k*2^64*(2^64)^n) =
      (2^64)^k*(2^64*(w*(2^64)^n)) by ring, Nat.mul_div_cancel_left _ (by positivity),
      Nat.mul_mod_right]

private theorem origin_check :
    ([false,true].all fun axis => (List.range (degree (!axis)+1)).all fun j =>
      (List.range (degree axis+1)).all fun i =>
        read64 (originMask axis) (index axis j i) == if i = 0 then 2^64-1 else 0) = true := by
  decide +kernel

theorem origin_at {a : Bool} {j i : ℕ} (hj : j ≤ degree (!a)) (hi : i ≤ degree a) :
    read64 (originMask a) (index a j i) = if i = 0 then 2^64-1 else 0 :=
  beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp origin_check
    a (by cases a <;> simp)) j (List.mem_range.mpr (by omega))) i (List.mem_range.mpr (by omega)))

theorem move_at {a : Bool} {j i d : ℕ} (hj : j ≤ degree (!a)) (hi : i ≤ degree a)
    (hd : d ≤ degree a) (s w : ℕ) : read64 (move a s d w) (index a j i) =
      if i = d then read64 w (index a j s) else 0 := by
  rw [move,read_move_up]
  by_cases h : d ≤ i
  · have h₀ : stride a*d ≤ index a j i := by cases a <;> simp [stride,index] <;> omega
    have h₁ : index a j i-stride a*d = index a j (i-d) := by
      cases a <;> simp [stride,index] <;> omega
    rw [ite_eq_left h₀,h₁,read_and,origin_at hj ((Nat.sub_le _ _).trans hi)]
    by_cases he : i = d
    · subst i
      rw [Nat.sub_self,ite_eq_left rfl,ite_eq_left rfl,drop_read,
        show stride a*s+index a j 0=index a j s by cases a <;> simp [stride,index,add_comm],
        Nat.and_two_pow_sub_one_eq_mod,read_form,Nat.mod_mod]
    · rw [ite_eq_right (by omega : i-d ≠ 0),ite_eq_right he,Nat.and_zero]
  · rw [ite_eq_right (by omega : i ≠ d)]
    split
    · rename_i hk
      have : a = true := by
        cases a
        · simp [index,stride,degree] at hk hj; omega
        · rfl
      subst a
      have hj' : j-1 ≤ degree (!true) := by omega
      have hi' : 62+i-d ≤ degree true := by simp [degree] at hd ⊢;omega
      have he : index true j i-stride true*d = index true (j-1) (62+i-d) := by
        simp [index,stride,degree] at hk hd ⊢;omega
      rw [he,read_and,origin_at hj' hi',ite_eq_right (by simp [degree] at hd;omega),
        Nat.and_zero]
    · rfl

end Replay

end FormalChemResearch.PerdewSunFx.D128
