module

public import FormalChemResearch.PerdewSunFx.BiForm


public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 300000

namespace Replay
open Blocks Partition

@[expose] def markers64 (n : ℕ) := 2^1791 * ∑ i ∈ range n, ((2:ℕ)^1792)^i

theorem markers_eq : flags = markers64 4410 := by
  have h (n : ℕ) :
      2^(1792*n)-1 = (∑ i ∈ range n, ((2:ℕ)^1792)^i)*(2^1792-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_mul,← ih,Nat.mul_succ,pow_add,pow_mul (2:ℕ) 1792 n,
        Nat.mul_sub,Nat.mul_one]
      have hh : 0 < ((2:ℕ)^1792)^n := by positivity
      omega
  unfold flags markers64 bits
  rw [h,Nat.mul_div_cancel _ (by positivity)]

theorem marker_succ (n : ℕ) :
    markers64 (n+1) = 2^1791 + 2^1792*markers64 n := by
  simp only [markers64,sum_range_succ',pow_succ',pow_zero,← mul_sum]
  ring

theorem marked {i n : ℕ} (hi : i < n) : (markers64 n).testBit (1791+i*1792) = true := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [marker_succ,zero_mul,add_zero,Nat.testBit_eq_decide_div_mod_eq]
      apply decide_eq_true
      omega
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.succ_mul,← add_assoc,← Nat.testBit_div_two_pow,marker_succ,
        Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (by norm_num),zero_add]
      exact ih (by omega)

@[expose] def Clean (n : ℕ) (z : ℤ) :=
  0 ≤ z ∧ ∀ i < n, z.toNat.testBit (1791+i*1792) = false

theorem clean_score {z : ℤ} (h : clearSign z = true) : Clean 4410 z := by
  simp only [clearSign,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  refine ⟨h.1,fun i hi => ?_⟩
  have he : z.toNat &&& flags = 0 := h.2
  have hm := congrArg (fun q : ℕ => q.testBit (1791+i*1792)) he
  simpa only [Nat.testBit_and,markers_eq,marked hi,Bool.and_true,Nat.zero_testBit] using hm

theorem peel {n : ℕ} {z c : ℤ} (h : Clean (n+1) (c+Y*z)) (hc : |c| ≤ 2^1790) :
    0 ≤ c ∧ Clean n z := by
  unfold Y bits at h
  have h₀ := h.1
  have h₁ := h.2 0 (by omega)
  rw [zero_mul,add_zero,Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at h₁
  obtain ⟨ha,hb⟩ := abs_le.mp hc
  have hz : 0 ≤ z := by omega
  have he : (c+2^1792*z).toNat / 2^1792 = z.toNat := by omega
  refine ⟨by omega,hz,fun i hi => ?_⟩
  rw [← he,Nat.testBit_div_two_pow,add_assoc,← Nat.succ_mul]
  exact h.2 _ (by omega)

theorem sign_sum {n : ℕ} {f : ℕ → ℤ}
    (h : Clean n (∑ i ∈ range n, f i*Y^i)) (hf : ∀ i < n, |f i| ≤ 2^1790) :
    ∀ i < n, 0 ≤ f i := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have he : (∑ i ∈ range (n+1), f i*Y^i) =
        f 0 + Y * ∑ i ∈ range n, f (i+1)*Y^i := by
      rw [sum_range_succ',pow_zero,mul_one,add_comm,mul_sum]
      exact congrArg _ (sum_congr rfl fun i _ => by rw [pow_succ];ring)
    rw [he] at h
    obtain ⟨h₀,h₁⟩ := peel h (hf 0 (by omega))
    rintro (_|i) hi
    · exact h₀
    · exact ih (f:=fun j => f (j+1)) h₁ (fun j hj => hf _ (by omega)) i (by omega)

end Replay

end FormalChemResearch.PerdewSunFx.D128
