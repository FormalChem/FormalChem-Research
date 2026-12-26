module

public import FormalChemResearch.Common.Dyadic

@[expose] public section
namespace FormalChemResearch.Common.QInterval

variable {I J : QInterval} {x y : ℝ}

def add (I J : QInterval) : QInterval :=
  ⟨I.lo + J.lo, I.hi + J.hi, add_le_add I.valid J.valid⟩

def neg (I : QInterval) : QInterval := ⟨-I.hi, -I.lo, neg_le_neg I.valid⟩

def sub (I J : QInterval) := I.add J.neg

theorem mem_add (hx : mem x I) (hy : mem y J) : mem (x + y) (I.add J) := by
  simpa [mem, add] using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

theorem mem_neg (hx : mem x I) : mem (-x) I.neg := by
  simpa [mem, neg] using And.intro (neg_le_neg hx.2) (neg_le_neg hx.1)

theorem mem_sub (hx : mem x I) (hy : mem y J) : mem (x - y) (I.sub J) :=
  mem_add hx (mem_neg hy)

def span (a b : ℚ) : QInterval := ⟨min a b, max a b, min_le_max⟩

def hull (I J : QInterval) : QInterval :=
  ⟨min I.lo J.lo, max I.hi J.hi,
    (min_le_left ..).trans (I.valid.trans (le_max_left ..))⟩

theorem mem_hull_left (hx : mem x I) (J : QInterval) : mem x (I.hull J) :=
  ⟨(Rat.cast_le.mpr (min_le_left ..)).trans hx.1, hx.2.trans (Rat.cast_le.mpr (le_max_left ..))⟩

theorem mem_hull_right (I : QInterval) (hx : mem x J) : mem x (I.hull J) :=
  ⟨(Rat.cast_le.mpr (min_le_right ..)).trans hx.1, hx.2.trans (Rat.cast_le.mpr (le_max_right ..))⟩

theorem mem_between {a b : ℝ} (ha : mem a I) (hb : mem b I) (h : a ≤ x) (k : x ≤ b) :
    mem x I := ⟨ha.1.trans h, k.trans hb.2⟩

theorem mem_linear {a b : ℝ} (ha : mem (x * a) I) (hb : mem (x * b) I)
    (h : a ≤ y) (k : y ≤ b) : mem (x * y) I := by
  rcases le_total 0 x with hx | hx
  · exact mem_between ha hb (mul_le_mul_of_nonneg_left h hx) (mul_le_mul_of_nonneg_left k hx)
  · exact mem_between hb ha (mul_le_mul_of_nonpos_left k hx) (mul_le_mul_of_nonpos_left h hx)

def scaleQ (q : ℚ) (I : QInterval) := span (q * I.lo) (q * I.hi)

theorem mem_scaleQ (q : ℚ) (hx : mem x I) : mem (q * x) (scaleQ q I) := by
  apply mem_linear _ _ hx.1 hx.2
  · rw [← Rat.cast_mul]
    exact ⟨Rat.cast_le.mpr (min_le_left ..), Rat.cast_le.mpr (le_max_left ..)⟩
  · rw [← Rat.cast_mul]
    exact ⟨Rat.cast_le.mpr (min_le_right ..), Rat.cast_le.mpr (le_max_right ..)⟩

def mul (I J : QInterval) := hull (scaleQ J.lo I) (scaleQ J.hi I)

theorem mem_mul (hx : mem x I) (hy : mem y J) : mem (x * y) (I.mul J) := by
  apply mem_linear _ _ hy.1 hy.2
  · rw [mul_comm]
    exact mem_hull_left (mem_scaleQ _ hx) _
  · rw [mul_comm]
    exact mem_hull_right _ (mem_scaleQ _ hx)

def inv (I : QInterval) (h : 0 < I.lo ∨ I.hi < 0) : QInterval :=
  ⟨I.hi⁻¹, I.lo⁻¹, h.elim (fun p => inv_anti₀ p I.valid)
    (fun n => (inv_le_inv_of_neg n (I.valid.trans_lt n)).mpr I.valid)⟩

theorem mem_inv_pos (hx : mem x I) (h : 0 < I.lo) : mem x⁻¹ (I.inv (.inl h)) := by
  have p : (0 : ℝ) < I.lo := by exact_mod_cast h
  simp only [mem, inv, Rat.cast_inv]
  exact ⟨inv_anti₀ (p.trans_le hx.1) hx.2, inv_anti₀ p hx.1⟩

theorem mem_inv_neg (hx : mem x I) (h : I.hi < 0) : mem x⁻¹ (I.inv (.inr h)) := by
  have n : (I.hi : ℝ) < 0 := by exact_mod_cast h
  have m := hx.2.trans_lt n
  simp only [mem, inv, Rat.cast_inv]
  exact ⟨(inv_le_inv_of_neg n m).mpr hx.2, (inv_le_inv_of_neg m (hx.1.trans_lt m)).mpr hx.1⟩

def pow (I : QInterval) : ℕ → QInterval
  | 0 => point 1
  | n + 1 => (pow I n).mul I

theorem mem_pow (hx : mem x I) (n : ℕ) : mem (x ^ n) (I.pow n) := by
  induction n with
  | zero => simp [mem, pow, point]
  | succ n ih => rw [pow_succ, pow]; exact mem_mul ih hx

end FormalChemResearch.Common.QInterval
