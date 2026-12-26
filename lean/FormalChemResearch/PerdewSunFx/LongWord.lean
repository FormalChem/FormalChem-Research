module

public import FormalChemResearch.PerdewSunFx.FloorSound


public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 300000

namespace Replay
open Blocks Partition

@[expose] def mask := (2^63-1)*((2^(64*3906)-1)/(2^64-1):ℕ)

@[expose] def average (s w : ℕ) := ((w + (w >>> (64*s))) >>> 1) &&& mask

theorem read_form (w k : ℕ) : read64 w k = w / (2^64)^k % 2^64 := by
  change (w >>> (64*k)) &&& (2^64-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]

theorem drop_read (w s k : ℕ) : read64 (w >>> (64*s)) k = read64 w (s+k) := by
  unfold read64
  change ((w >>> (64*s)) >>> (64*k)) &&& (2^64-1) = _
  rw [← Nat.shiftRight_add,mul_add]
  rfl

theorem read_and (w v k : ℕ) : read64 (w &&& v) k = read64 w k &&& read64 v k := by
  change (((w &&& v) >>> (64*k)) &&& (2^64-1)) =
    ((w >>> (64*k)) &&& (2^64-1)) &&& ((v >>> (64*k)) &&& (2^64-1))
  rw [Nat.shiftRight_and_distrib]
  generalize w >>> (64*k) = a
  generalize v >>> (64*k) = b
  generalize (2:ℕ)^64-1 = c
  rw [Nat.and_assoc,Nat.and_assoc,Nat.and_comm c,Nat.and_assoc,Nat.and_self]

theorem read_or (w v k : ℕ) : read64 (w ||| v) k = read64 w k ||| read64 v k := by
  change (((w ||| v) >>> (64*k)) &&& (2^64-1)) =
    ((w >>> (64*k)) &&& (2^64-1)) ||| ((v >>> (64*k)) &&& (2^64-1))
  rw [Nat.shiftRight_or_distrib,Nat.and_or_distrib_right]

theorem read_succ (x k : ℕ) : read64 x (k+1) = read64 (x/2^64) k := by
  rw [read_form,read_form,Nat.div_div_eq_div_mul,pow_succ']

theorem add_read (x y i : ℕ) (h : ∀ k ≤ i, read64 x k + read64 y k < 2^64) :
    read64 (x+y) i = read64 x i + read64 y i := by
  induction i generalizing x y with
  | zero =>
    have hh := h 0 le_rfl
    simp only [read_form,pow_zero,Nat.div_one] at hh ⊢
    exact (Nat.add_mod _ _ _).trans (Nat.mod_eq_of_lt hh)
  | succ i ih =>
    have hh := h 0 (Nat.zero_le _)
    simp only [read_form,pow_zero,Nat.div_one] at hh
    rw [read_succ,read_succ x,read_succ y,show (x+y)/2^64=x/2^64+y/2^64 by omega]
    apply ih
    intro k hk
    rw [← read_succ,← read_succ]
    exact h _ (Nat.succ_le_succ hk)

private theorem mask_check :
    ((List.range 3906).all fun i => read64 mask i == 2^63-1) = true := by decide +kernel

theorem mask_at {i : ℕ} (hi : i < 3906) : read64 mask i = 2^63-1 :=
  beq_iff_eq.mp (List.all_eq_true.mp mask_check i (List.mem_range.mpr hi))

theorem prefix_bound {w : ℕ} (h : Bounded w) {i : ℕ} (hi : i < 3906) :
    read64 w i < 2^63 := by
  have hb := h (i/62) (by omega) (i%62) (by omega)
  rwa [show 62*(i/62)+i%62=i by omega] at hb

theorem average_bound (s w : ℕ) : Bounded (average s w) := by
  intro i hi j hj
  rw [average,read_and,mask_at (by omega)]
  exact lt_of_le_of_lt Nat.and_le_right (by decide)

theorem average_read {w s i : ℕ} (h : Bounded w) (hi : s+i < 3906) :
    read64 (average s w) i = (read64 w i + read64 w (s+i))/2 := by
  have he := add_read w (w >>> (64*s)) i (by
    intro k hk
    rw [drop_read]
    have := prefix_bound h (i:=k) (by omega)
    have := prefix_bound h (i:=s+k) (by omega)
    omega)
  rw [drop_read] at he
  rw [average,read_and,mask_at (by omega),Nat.and_two_pow_sub_one_eq_mod,← he]
  generalize w + (w >>> (64*s)) = z
  rw [read_form,read_form,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,mul_comm (2^1),
    ← Nat.div_div_eq_div_mul,Nat.mod_mod_of_dvd _ (by decide : (2:ℕ)^63 ∣ 2^64)]
  exact (Nat.mod_mul_right_div_self _ 2 (2^63)).symm

end Replay

end FormalChemResearch.PerdewSunFx.D128
