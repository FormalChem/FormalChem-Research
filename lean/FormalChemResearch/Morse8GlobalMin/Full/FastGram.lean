module

public import FormalChemResearch.Morse8GlobalMin.Full.PackedGram

@[expose] public section


/-! Kronecker substitution for Gram products. Two 56-bit digits multiply
to at most 112 bits. At most 57 such terms enter a 128-bit coefficient. -/

namespace Morse8
namespace Convolution
set_option maxHeartbeats 2500000

def radix : ℕ := 2^128
def size : ℕ := 2^56

def digit (a k : ℕ) := (a >>> (56*k)) % size

noncomputable def up (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => up a k + digit a k * radix^k

noncomputable def down (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => down a k * radix + digit a k

noncomputable def mass (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => mass a k + digit a k

noncomputable def scalar (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => scalar a b k + digit a k * digit b k

private theorem digit_lt (a k : ℕ) : digit a k < size :=
  Nat.mod_lt _ (by decide)

private theorem up_low (a k : ℕ) : up a k * radix ≤ 2*size*radix^k := by
  induction k with
  | zero => simp [up]
  | succ k ih =>
    rw [up,add_mul,pow_succ]
    have hd := Nat.mul_le_mul_right (radix^k*radix) (digit_lt a k).le
    have hh := Nat.mul_le_mul_left (size*radix^k) (show 2 ≤ radix by decide)
    linarith only [ih,hd,hh]

private theorem up_split (a n k : ℕ) (h : k < n) :
    ∃ v, up a n = v * radix^(k+1) + (up a k + digit a k*radix^k) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with hn|rfl
    · obtain ⟨v,hv⟩ := ih hn
      refine ⟨v + digit a n * radix^(n-(k+1)),?_⟩
      rw [up,hv,add_mul,mul_assoc (digit a n),← pow_add,Nat.sub_add_cancel hn]
      ring
    · exact ⟨0,by simp [up]⟩

private theorem split_product (a b n k : ℕ) (h : k ≤ n) :
    ∃ v r, up a n * down b k * radix =
        v * radix^(k+1) + scalar a b k * radix^k + r ∧
      r*radix ≤ k*(2*size*size)*radix^k := by
  induction k with
  | zero => exact ⟨0,0,by simp [down,scalar]⟩
  | succ k ih =>
    obtain ⟨v,r,hv,hr⟩ := ih (by omega)
    obtain ⟨w,hw⟩ := up_split a n k h
    refine ⟨v+w*digit b k,r*radix+up a k*radix*digit b k,?_,?_⟩
    · rw [down,scalar]
      have hx := congrArg (fun z => z * radix) hv
      have hy := congrArg (fun z => z * digit b k * radix) hw
      simp only [pow_succ] at hx hy ⊢
      linear_combination hx + hy
    · rw [add_mul,pow_succ]
      have ht := Nat.mul_le_mul (up_low a k) (digit_lt b k).le
      exact le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ hr) (Nat.mul_le_mul_right _ ht))
        (le_of_eq (by ring))

private theorem coefficient (a b n : ℕ) (hn : n ≤ 57) :
    up a n * down b n * radix / radix^n % radix = scalar a b n := by
  obtain ⟨v,r,hv,hr⟩ := split_product a b n n le_rfl
  have hp : 0 < radix^n := pow_pos (by decide) _
  have lt : r < radix^n := by
    have h := Nat.mul_lt_mul_of_pos_right
      (show n*(2*size*size) < radix from lt_of_le_of_lt (Nat.mul_le_mul_right _ hn) (by decide)) hp
    exact lt_of_mul_lt_mul_right (hr.trans_lt (h.trans_eq (mul_comm _ _))) (Nat.zero_le _)
  have hs : scalar a b n ≤ n*(size*size) := by
    clear hv hr hp hn lt
    induction n with
    | zero => simp [scalar]
    | succ n ih =>
      rw [scalar,Nat.succ_mul]
      exact Nat.add_le_add ih (Nat.mul_le_mul (digit_lt _ _).le (digit_lt _ _).le)
  have hs' : scalar a b n < radix := lt_of_le_of_lt (hs.trans (Nat.mul_le_mul_right _ hn)) (by decide)
  rw [hv,pow_succ,show v*(radix^n*radix)+scalar a b n*radix^n+r =
    r + radix^n*(scalar a b n + radix*v) by ring, Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt lt,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hs']

noncomputable def fastDot (a b n : ℕ) : ℤ :=
  (up a n * down b n * radix / radix^n % radix : ℕ) +
    (n:ℤ)*2^110 - ((mass a n:ℤ) + mass b n)*2^55

theorem fast_eq (a b n : ℕ) (hn : n ≤ 57) : fastDot a b n = packedDot a b n := by
  rw [fastDot,coefficient _ _ _ hn]
  clear hn
  induction n with
  | zero => simp [scalar,mass,packedDot]
  | succ n ih =>
    rw [scalar,mass,mass,packedDot,← ih]
    simp only [gramDigit,digit,size]
    push_cast
    ring

end Convolution

variable {ι : Type}

noncomputable def fastApprox (T : Finset ι) (A : ι → ι → ℤ) (w : ι → ℕ) (n : ℕ) :=
  decide (∀ i ∈ T, ∀ j ∈ T, |A i j*unitZ - Convolution.fastDot (w i) (w j) n| ≤ 500000000000000)

theorem fast_gram {T : Finset ι} {A : ι → ι → ℤ} {w : ι → ℕ} {n : ℕ}
    (h : fastApprox T A w n = true) (hn : n ≤ 57) : gramApprox T A w n = true := by
  refine decide_eq_true fun i hi j hj => ?_
  rw [← Convolution.fast_eq _ _ _ hn]
  exact of_decide_eq_true h i hi j hj

end Morse8
