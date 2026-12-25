module

public import FormalChemResearch.PerdewSunFx.ExactEntry

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

/-- A lane is recovered by rounding past all lower lanes, then taking
the symmetric representative of the residue. -/
@[expose] def lane (b : ℤ) (i : ℕ) (z : ℤ) :=
  ((z + b^i/2) / b^i + b/2) % b - b/2

@[expose] def encode (b : ℤ) (n : ℕ) (f : ℕ → ℤ) :=
  ∑ i ∈ range n, f i * b^i

theorem encode_small {b : ℤ} (hb : 4 ≤ b) {n : ℕ} {f : ℕ → ℤ}
    (hf : ∀ i < n, 4 * |f i| ≤ b) : 2 * |encode b n f| < b^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    have h := ih (fun i hi => hf i (by omega))
    have hn : 0 ≤ b^n := pow_nonneg (by omega) _
    have ht := mul_le_mul_of_nonneg_right (hf n (by omega)) hn
    rw [encode,sum_range_succ,pow_succ]
    have he := abs_add_le (encode b n f) (f n * b^n)
    rw [abs_mul,abs_of_nonneg hn] at he
    unfold encode at *
    rw [mul_comm (b^n) b]
    have hg := mul_le_mul_of_nonneg_right hb hn
    rw [mul_assoc] at ht
    omega

theorem lane_encode {b : ℤ} (hb : 4 ≤ b) {n : ℕ} {f : ℕ → ℤ}
    (hf : ∀ i < n, 4 * |f i| ≤ b) {i : ℕ} (hi : i < n) :
    lane b i (encode b n f) = f i := by
  let q := encode b (n-(i+1)) (fun j => f (i+1+j))
  have dec : encode b n f = encode b i f + (f i + q*b)*b^i := by
    unfold q encode
    conv => lhs; arg 1; rw [show n = i+1+(n-(i+1)) by omega]
    rw [sum_range_add,sum_range_succ,add_mul,add_assoc]
    simp only [pow_add,pow_succ,mul_sum,mul_assoc,mul_comm,mul_left_comm]
  have hs := encode_small hb (n:=i) (f:=f) (fun j hj => hf j (by omega))
  have := le_abs_self (encode b i f)
  have := neg_le_abs (encode b i f)
  have := le_abs_self (f i)
  have := neg_le_abs (f i)
  have hp : 0 < b^i := pow_pos (by omega) _
  have he : (encode b i f + b^i/2) / b^i = 0 :=
    Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have hr : (f i + b/2)%b = f i + b/2 :=
    Int.emod_eq_of_lt (by have := hf i hi; omega) (by have := hf i hi; omega)
  rw [lane,dec,add_right_comm,Int.add_mul_ediv_right _ _ hp.ne',he,zero_add,
    add_right_comm,Int.add_mul_emod_self_right,hr,add_sub_cancel_right]

theorem encode_add (b : ℤ) (n : ℕ) (f g : ℕ → ℤ) :
    encode b n (fun i => f i + g i) = encode b n f + encode b n g := by
  simp [encode,add_mul,sum_add_distrib]

theorem encode_scale (b : ℤ) (n : ℕ) (z : ℤ) (f : ℕ → ℤ) :
    encode b n (fun i => z * f i) = z * encode b n f := by
  simp only [encode,mul_assoc,mul_sum]

theorem choose_bound {n d : ℕ} (hn : n ≤ d) (i : ℕ) :
    |(n.choose i : ℤ)| ≤ 2^d := by
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast (Nat.choose_le_two_pow n i).trans (Nat.pow_le_pow_right (by decide) hn)

theorem sum_abs_bound {n : ℕ} {f : ℕ → ℤ} {a : ℤ} (hf : ∀ i < n, |f i| ≤ a) :
    |∑ i ∈ range n, f i| ≤ n*a := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using (sum_le_sum (s := range n) fun i hi => hf i (mem_range.mp hi))

end FormalChemResearch.PerdewSunFx.D128
