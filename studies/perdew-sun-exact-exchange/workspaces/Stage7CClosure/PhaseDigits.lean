import Stage7CClosure.PhaseVector
import Stage7CClosure.PhaseMatrix

noncomputable section
namespace Stage7C.Phase.Vector
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

def encode (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ i : Fin n, f i.val * (base:ℤ)^i.val

def word (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i : Fin n, f i.val * base^i.val

theorem cast_word (n : ℕ) (f : ℕ → ℕ) :
    (word n f : ℤ) = encode n (fun i => f i) := by
  simp [word,encode]

theorem word_succ (n : ℕ) (f : ℕ → ℕ) :
    word (n+1) f = f 0 + base * word n (fun i => f (i+1)) := by
  rw [word,Fin.sum_univ_succ,word,Finset.mul_sum]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem shift_eq (n : ℕ) : shift n = base^n := by
  change (1:ℕ) <<< (416*n) = (2^416)^n
  rw [Nat.shiftLeft_eq,one_mul,pow_mul]

theorem ones_eq (n : ℕ) (k : ℕ) : k * ones n = word n (fun _ => k) := by
  have h : base^n = 1 + word n (fun _ => 1) * (base-1) := by
    induction n with
    | zero => simp [word]
    | succ n ih =>
      rw [word_succ,pow_succ,ih]
      have hb : 1 + (base-1) = base := by decide +kernel
      linear_combination hb.symm
  change k * ((shift n - 1) / (base - 1)) = _
  rw [shift_eq,h,Nat.add_sub_cancel_left,Nat.mul_div_cancel _ (by decide : 0 < base-1)]
  simp [word,Finset.mul_sum]

theorem lane_eq (x k : ℕ) : lane x k = (x / base^k) % base := by
  change ((x >>> (416*k)) % base) = _
  rw [Nat.shiftRight_eq_div_pow,pow_mul]; rfl

theorem lane_word {n k : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < base) (hk : k < n) :
    lane (word n f) k = f k := by
  rw [lane_eq]
  induction n generalizing k f with
  | zero => omega
  | succ n ih =>
    rw [word_succ]
    have h := Nat.div_eq_of_lt (hf 0 (by omega))
    cases k with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf _ (by omega))]
    | succ k =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0 < base),
        h,zero_add]
      exact ih (f := fun i => f (i+1)) (fun i hi => hf _ (by omega)) (by omega)

theorem shift_and (x y n : ℕ) :
    (x &&& y) >>> n = (x >>> n) &&& (y >>> n) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftRight,Nat.testBit_and]

theorem word_and {n : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < n, f i < base)
    (hg : ∀ i < n, g i < base) :
    word n f &&& word n g = word n (fun i => f i &&& g i) := by
  induction n generalizing f g with
  | zero => simp [word]
  | succ n ih =>
    have cut (x : ℕ) := (Nat.div_add_mod x base).symm
    rw [cut (word (n+1) f &&& word (n+1) g)]
    have lo (u : ℕ → ℕ) (hu : u 0 < base) : word (n+1) u % base = u 0 := by
      rw [word_succ,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu]
    have hi (u : ℕ → ℕ) (hu : u 0 < base) :
        word (n+1) u >>> 416 = word n (fun i => u (i+1)) := by
      rw [Nat.shiftRight_eq_div_pow,word_succ]
      change (_ + base * _) / base = _
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < base),Nat.div_eq_of_lt hu,zero_add]
    have hf0 := hf 0 (Nat.succ_pos n)
    have hg0 := hg 0 (Nat.succ_pos n)
    rw [show (word (n+1) f &&& word (n+1) g) / base =
        (word (n+1) f &&& word (n+1) g) >>> 416 from (Nat.shiftRight_eq_div_pow _ _).symm,
      shift_and,hi f hf0,hi g hg0,ih (f := fun i => f (i+1)) (g := fun i => g (i+1))
      (fun i h => hf _ (by omega)) (fun i h => hg _ (by omega))]
    have m (x y : ℕ) : (x &&& y) % base = x % base &&& y % base := Nat.and_mod_two_pow
    rw [m,lo f hf0,lo g hg0,word_succ,add_comm]

end Stage7C.Phase.Vector
