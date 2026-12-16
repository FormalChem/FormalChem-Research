import Conjectures.ZZUnimodality.Catacondensed.Enclosure

namespace ZZCatacondensedUnimod.Bounds

/-- A fraction with no gcd step. Comparisons are cross products of integers. -/
structure Fr where
  n : ℤ
  d : ℕ
  pos : 0 < d

namespace Fr

def ofInt (z : ℤ) : Fr := ⟨z,1,Nat.zero_lt_one⟩
def tick (z : ℤ) : Fr := ⟨z,100000,by decide⟩
instance : Zero Fr := ⟨ofInt 0⟩
instance : One Fr := ⟨ofInt 1⟩
instance : Add Fr := ⟨fun x y => ⟨x.n*y.d+y.n*x.d,x.d*y.d,Nat.mul_pos x.pos y.pos⟩⟩
instance : Sub Fr := ⟨fun x y => ⟨x.n*y.d-y.n*x.d,x.d*y.d,Nat.mul_pos x.pos y.pos⟩⟩
instance : Mul Fr := ⟨fun x y => ⟨x.n*y.n,x.d*y.d,Nat.mul_pos x.pos y.pos⟩⟩
def le (x y : Fr) : Bool := decide (x.n*y.d ≤ y.n*x.d)
def low (x y : Fr) := if le x y then x else y
def high (x y : Fr) := if le x y then y else x
def sq (x : Fr) := x*x

/-- Only called with a nonnegative odds ratio in the interval proof. -/
def oddsToProb (x : Fr) : Fr :=
  ⟨x.n,x.d+x.n.toNat,Nat.add_pos_left x.pos _⟩

def divPos (x y : Fr) : Fr :=
  if h : 0 < y.n.toNat then ⟨x.n*y.d,x.d*y.n.toNat,Nat.mul_pos x.pos h⟩ else 0

noncomputable def val (x : Fr) : ℝ := x.n / (x.d:ℝ)

private theorem pd (x : Fr) : (0:ℝ) < x.d := by exact_mod_cast x.pos

@[simp] theorem val_tick (z : ℤ) : (tick z).val = ticks z := by simp [tick,val,ticks]
@[simp] theorem val_int (z : ℤ) : (ofInt z).val = z := by simp [ofInt,val]
@[simp] theorem val_zero : val 0 = 0 := by change val (ofInt 0) = _; simp
@[simp] theorem val_one : val 1 = 1 := by change val (ofInt 1) = _; simp

@[simp] theorem val_add (x y : Fr) : (x+y).val = x.val+y.val := by
  have := pd x
  have := pd y
  change val ⟨_,_,Nat.mul_pos x.pos y.pos⟩ = _
  simp only [val,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  field_simp

@[simp] theorem val_sub (x y : Fr) : (x-y).val = x.val-y.val := by
  have := pd x
  have := pd y
  change val ⟨_,_,Nat.mul_pos x.pos y.pos⟩ = _
  simp only [val,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  field_simp

@[simp] theorem val_mul (x y : Fr) : (x*y).val = x.val*y.val := by
  change val ⟨_,_,Nat.mul_pos x.pos y.pos⟩ = _
  simp [val,div_mul_div_comm]

@[simp] theorem le_iff (x y : Fr) : le x y ↔ x.val ≤ y.val := by
  rw [le,decide_eq_true_eq,val,val,div_le_div_iff₀ (pd x) (pd y)]
  norm_cast

@[simp] theorem val_low (x y : Fr) : (low x y).val = min x.val y.val := by
  unfold low
  split <;> simp_all [min_def]

@[simp] theorem val_high (x y : Fr) : (high x y).val = max x.val y.val := by
  unfold high
  split <;> simp_all [max_def]

@[simp] theorem val_sq (x : Fr) : x.sq.val = x.val^2 := by simp [sq,pow_two]

theorem val_prob {x : Fr} (h : 0 ≤ x.val) : x.oddsToProb.val = x.val/(1+x.val) := by
  have xp := pd x
  have xn : (0:ℝ) ≤ x.n := (le_div_iff₀ xp).mp h |>.trans' (by simp)
  have e : (x.n.toNat:ℝ) = x.n := by
    exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ x.n by exact_mod_cast xn)
  simp only [oddsToProb,val,Nat.cast_add,e]
  field_simp

theorem val_div {x y : Fr} (h : 0 < y.val) : (divPos x y).val = x.val/y.val := by
  have yp := pd y
  have yn : (0:ℝ) < y.n := by simpa using (lt_div_iff₀ yp).mp h
  have hn : 0 < y.n := by exact_mod_cast yn
  have e : (y.n.toNat:ℝ) = y.n := by exact_mod_cast Int.toNat_of_nonneg hn.le
  simp only [divPos,dite_eq_left (show 0 < y.n.toNat by omega),val,
    Nat.cast_mul,Int.cast_mul,Int.cast_natCast,e]
  field_simp

end Fr
end ZZCatacondensedUnimod.Bounds
