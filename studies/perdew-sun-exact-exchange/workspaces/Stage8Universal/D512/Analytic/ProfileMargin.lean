import Stage8Universal.D512.Analytic.BernsteinUniqueness

noncomputable section
namespace Stage8Universal.D512.Candidate
open Stage8Universal.Core Stage8Universal.Bernstein Finset
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

theorem div_gap (a : ℤ) {d : ℤ} (hd : 0 < d) :
    (a:ℝ)/d ≤ ((a/d:ℤ):ℝ) + 1 := by
  rw [div_le_iff₀ (by exact_mod_cast hd : 0 < (d:ℝ))]
  have h : a ≤ (a/d+1)*d := by
    have h := Int.emod_lt_of_pos a hd
    rw [Int.emod_def,mul_comm] at h
    rw [add_mul,one_mul]
    omega
  exact_mod_cast h

def realStep (b : Box) (n : ℕ) (f : ℕ → ℝ) (i : ℕ) :=
  lin n b.u b.v f i / (((n:ℝ)+1)*b.v)

def realClear (b : Box) (f : ℕ → ℤ) : ℕ → ℕ → ℝ
  | 0 => fun i => f i
  | k+1 => realStep b (61+k) (realClear b f k)

theorem realClear_val {b : Box} (hv : 0 < b.v) (f : ℕ → ℤ) (y : ℝ) (k : ℕ) :
    value y (realClear b f k) (61+k) 0 =
      factor b y ^ k * value y (fun i => (f i:ℝ)) 61 0 := by
  induction k with
  | zero => simp only [realClear,pow_zero,one_mul]
  | succ k ih =>
    rw [realClear,show 61+k.succ = (61+k)+1 by omega]
    unfold realStep
    simp only [div_eq_inv_mul,value_mul]
    rw [linear_identity,ih,pow_succ,factor]
    field_simp

theorem realClear_floor {b : Box} (hu : b.u ≤ b.v) (hv : 0 < b.v)
    (f : ℕ → ℤ) (k : ℕ) :
    ∀ i ≤ 61+k, realClear b f k i ≤ (clearDirect 61 b f k i:ℝ) + k := by
  induction k with
  | zero => intro i hi; simp [realClear,clearDirect]
  | succ k ih =>
    intro i hi
    let n := 61+k
    let a := clearDirect 61 b f k
    let r := realClear b f k
    let d : ℤ := ((n+1:ℕ):ℤ)*b.v
    have hd : 0 < d := by unfold d; positivity
    have hi' : i ≤ n+1 := hi
    have hz : 0 ≤ (n:ℝ)+1-i := sub_nonneg.mpr (by exact_mod_cast hi')
    have ht : ((n:ℝ)+1-i)*b.u*r i ≤ ((n:ℝ)+1-i)*b.u*((a i:ℝ)+k) := by
      by_cases he : i = n+1
      · simp [he]
      exact mul_le_mul_of_nonneg_left (ih i (by unfold n at *;omega)) (by positivity)
    have ht' : (i:ℝ)*b.v*r (i-1) ≤ i*(b.v:ℝ)*((a (i-1):ℝ)+k) :=
      mul_le_mul_of_nonneg_left (ih _ (by omega)) (by positivity)
    have hnum : (linearNum n b.u b.v a i:ℝ) =
        ((n:ℝ)+1-i)*b.u*(a i:ℝ)+(i:ℝ)*b.v*(a (i-1):ℝ) := by
      unfold linearNum
      rw [Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Nat.cast_sub hi']
      cases i <;> simp [atPrev]
    have he : ((d:ℤ):ℝ) = ((n:ℝ)+1)*b.v := by unfold d; push_cast; rfl
    have hm := mul_le_mul_of_nonneg_left (by exact_mod_cast hu : (b.u:ℝ) ≤ b.v)
      (show 0 ≤ ((n:ℝ)+1-i)*k by positivity)
    change lin n b.u b.v r i / (((n:ℝ)+1)*b.v) ≤
      ((linearNum n b.u b.v a i / d : ℤ):ℝ) + (k.succ:ℝ)
    rw [Nat.cast_succ, ← he,add_comm (k:ℝ) 1,← add_assoc]
    refine le_trans ?_ (add_le_add_left (div_gap (linearNum n b.u b.v a i) hd) _)
    rw [div_le_iff₀ (by exact_mod_cast hd : (0:ℝ) < d),add_mul,
      div_mul_cancel₀ _ (by exact_mod_cast hd.ne' : (d:ℝ) ≠ 0),hnum,he,lin]
    linarith only [ht,ht',hm]

def trunc (f : ℕ → ℕ → ℝ) (i j : ℕ) : ℤ := ⌊f i j⌋

def tmp (a : Table) (i j : ℕ) :=
  elevateSum 62 10 (fun l => a l j) i 11 / (binom 62 10:ℤ)

def up (n d : ℕ) (f : ℕ → ℕ → ℝ) (i j : ℕ) :=
  promoted n d (fun q => promoted 62 10 (fun l => f l q) i) j

theorem up_floor {n d : ℕ} (hd : d ≤ n) (f : ℕ → ℕ → ℝ)
    {i j : ℕ} (hi : i ≤ 62) (hj : j ≤ n) :
    up n d f i j ≤ (elevateSum n d (tmp (trunc f) i) j (d+1):ℝ) / binom n d + 2 := by
  rw [Laguerre.binom_eq hd,elevate_eq,div_eq_inv_mul]
  refine promoted_mono hd hj (g := fun l => (tmp (trunc f) i l:ℝ)) ?_
  intro q _
  have h : promoted 62 10 (fun l => f l q) i ≤
      promoted 62 10 (fun l => (trunc f l q:ℝ)) i + 1 :=
    promoted_mono (by decide +kernel) hi (fun l _ => (Int.lt_floor_add_one (f l q)).le)
  apply le_trans h
  unfold tmp
  have gap := div_gap (elevateSum 62 10 (fun l => trunc f l q) i 11)
    (by decide +kernel : (0:ℤ) < binom 62 10)
  rw [Int.cast_natCast,elevate_eq,Laguerre.binom_eq (by decide +kernel : 10 ≤ 62),div_eq_inv_mul] at gap
  unfold promoted weight
  rw [Laguerre.binom_eq (by decide +kernel : 10 ≤ 62)]
  linarith only [gap]

end Stage8Universal.D512.Candidate
