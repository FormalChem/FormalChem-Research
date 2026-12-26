module

public import FormalChemResearch.Morse8GlobalMin.Full.Potential

@[expose] public section


/-! Outward-rounded fixed-point interval arithmetic for the separation cover. -/

namespace Morse8
open MorseSeparationAndTransition
set_option maxHeartbeats 1200000

def unitZ : ℤ := 1000000000000
noncomputable def fp (n : ℤ) : ℝ := n / (unitZ:ℝ)

structure Fixed where
  lo : ℤ
  hi : ℤ

def Fixed.has (a : Fixed) (x : ℝ) := fp a.lo ≤ x ∧ x ≤ fp a.hi
def fixed (n : ℤ) : Fixed := ⟨n,n⟩
instance : Add Fixed := ⟨fun a b => ⟨a.lo+b.lo,a.hi+b.hi⟩⟩
instance : Neg Fixed := ⟨fun a => ⟨-a.hi,-a.lo⟩⟩
instance : Sub Fixed := ⟨fun a b => a + -b⟩
instance : Mul Fixed := ⟨fun a b =>
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)) / unitZ,
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi)) / unitZ + 1⟩⟩
instance : Inv Fixed := ⟨fun a => ⟨unitZ^2/a.hi,unitZ^2/a.lo+1⟩⟩

theorem fixed_div_bounds (a b : ℤ) (hb : 0 < b) :
    ((a/b:ℤ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b+1:ℤ):ℝ) := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  exact ⟨by exact_mod_cast Int.ediv_mul_le a hb.ne',
    by exact_mod_cast (Int.lt_ediv_add_one_mul_self a hb).le⟩

private theorem upos : (0:ℝ) < unitZ := by norm_num [unitZ]

theorem fp_mono {m n : ℤ} (h : m ≤ n) : fp m ≤ fp n :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) upos.le

theorem fixed_has (n : ℤ) : (fixed n).has (fp n) := ⟨le_rfl,le_rfl⟩

variable {a b : Fixed} {x y : ℝ}

theorem Fixed.has.add (ha : a.has x) (hb : b.has y) : (a+b).has (x+y) := by
  change fp (a.lo+b.lo) ≤ x+y ∧ x+y ≤ fp (a.hi+b.hi)
  simpa only [fp,Int.cast_add,add_div] using
    (show fp a.lo+fp b.lo ≤ x+y ∧ x+y ≤ fp a.hi+fp b.hi from
      ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩)

theorem Fixed.has.sub (ha : a.has x) (hb : b.has y) : (a-b).has (x-y) := by
  change fp (a.lo + -b.hi) ≤ _ ∧ _ ≤ fp (a.hi + -b.lo)
  simpa only [fp,Int.cast_add,Int.cast_neg,add_div,neg_div,sub_eq_add_neg] using
    (show fp a.lo-fp b.hi ≤ x-y ∧ x-y ≤ fp a.hi-fp b.lo from
      ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩)

private theorem prod_bounds (hb : b.has y) (k : ℤ) :
    min (fp k*fp b.lo) (fp k*fp b.hi) ≤ fp k*y ∧
      fp k*y ≤ max (fp k*fp b.lo) (fp k*fp b.hi) := by
  rcases le_total 0 (fp k) with h|h
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left hb.1 h),
      le_max_of_le_right (mul_le_mul_of_nonneg_left hb.2 h)⟩
  · exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left hb.2 h),
      le_max_of_le_left (mul_le_mul_of_nonpos_left hb.1 h)⟩

theorem Fixed.has.mul (ha : a.has x) (hb : b.has y) : (a*b).has (x*y) := by
  have h (k l : ℤ) : ((k*l:ℤ):ℝ)/unitZ/unitZ = fp k * fp l := by
    unfold fp
    push_cast
    ring
  have hmin (k l : ℤ) : ((min k l:ℤ):ℝ)/unitZ/unitZ =
      min ((k:ℝ)/unitZ/unitZ) ((l:ℝ)/unitZ/unitZ) := by
    rw [Int.cast_min,min_div_div_right upos.le,min_div_div_right upos.le]
  have hmax (k l : ℤ) : ((max k l:ℤ):ℝ)/unitZ/unitZ =
      max ((k:ℝ)/unitZ/unitZ) ((l:ℝ)/unitZ/unitZ) := by
    rw [Int.cast_max,max_div_div_right upos.le,max_div_div_right upos.le]
  unfold has fp
  change fp (min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)) / unitZ) ≤ x*y ∧
    x*y ≤ fp (max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi)) / unitZ + 1)
  refine ⟨(div_le_div_of_nonneg_right (fixed_div_bounds _ unitZ (by decide)).1 upos.le).trans ?_,
    le_trans ?_ (div_le_div_of_nonneg_right (fixed_div_bounds _ unitZ (by decide)).2 upos.le)⟩
  · rw [hmin,hmin,hmin,h,h,h,h]
    rcases le_total 0 y with hy|hy
    · exact min_le_of_left_le ((prod_bounds hb _).1.trans (mul_le_mul_of_nonneg_right ha.1 hy))
    · exact min_le_of_right_le ((prod_bounds hb _).1.trans (mul_le_mul_of_nonpos_right ha.2 hy))
  · rw [hmax,hmax,hmax,h,h,h,h]
    rcases le_total 0 y with hy|hy
    · exact le_max_of_le_right ((mul_le_mul_of_nonneg_right ha.2 hy).trans (prod_bounds hb _).2)
    · exact le_max_of_le_left ((mul_le_mul_of_nonpos_right ha.1 hy).trans (prod_bounds hb _).2)

theorem Fixed.has.inv (ha : a.has x) (hp : 0 < a.lo) : (a⁻¹).has x⁻¹ := by
  have hl : 0 < fp a.lo := div_pos (by exact_mod_cast hp) upos
  have hh : 0 < a.hi := by
    by_contra! hn
    exact (not_lt_of_ge ((fp_mono hn).trans (by simp [fp]))) ((hl.trans_le ha.1).trans_le ha.2)
  have h (k : ℤ) : ((unitZ^2:ℤ):ℝ)/k/unitZ = (fp k)⁻¹ := by
    have := upos
    simp only [fp,Int.cast_pow,inv_div]
    rw [div_right_comm,sq, mul_div_cancel_right₀ _ this.ne']
  change fp (unitZ^2/a.hi) ≤ x⁻¹ ∧ x⁻¹ ≤ fp (unitZ^2/a.lo+1)
  refine ⟨(div_le_div_of_nonneg_right (fixed_div_bounds _ _ hh).1 upos.le).trans ?_,
    le_trans ?_ (div_le_div_of_nonneg_right (fixed_div_bounds _ _ hp).2 upos.le)⟩
  · rw [h]
    exact inv_anti₀ (hl.trans_le ha.1) ha.2
  · rw [h]
    exact inv_anti₀ hl ha.1

def Fixed.root (a : Fixed) : Fixed :=
  ⟨(a.lo*unitZ).toNat.sqrt, (a.hi*unitZ).toNat.sqrt+1⟩

theorem Fixed.has.root (ha : a.has x) (hp : 0 ≤ a.lo) : a.root.has (Real.sqrt x) := by
  have hu := upos
  have hh : 0 ≤ a.hi := by
    have hy := ha.1.trans ha.2
    rw [fp,fp,div_le_div_iff_of_pos_right hu] at hy
    exact hp.trans (by exact_mod_cast hy)
  have hs (n : ℤ) (hn : 0 ≤ n) :
      (((n*unitZ).toNat.sqrt:ℝ)/unitZ)^2 ≤ fp n ∧
      fp n ≤ ((((n*unitZ).toNat.sqrt:ℤ)+1:ℤ):ℝ)^2/(unitZ:ℝ)^2 := by
    have he : ((n*unitZ).toNat:ℝ) = (n:ℝ)*unitZ := by
      exact_mod_cast Int.toNat_of_nonneg (mul_nonneg hn (by decide : 0 ≤ unitZ))
    rw [fp,div_pow,div_le_div_iff₀ (sq_pos_of_pos hu) hu,div_le_div_iff₀ hu (sq_pos_of_pos hu)]
    have h₁ : ((n*unitZ).toNat.sqrt:ℝ)^2 ≤ (n:ℝ)*unitZ := by
      rw [← he]
      exact_mod_cast Nat.sqrt_le' _
    have h₂ : (n:ℝ)*unitZ ≤ ((((n*unitZ).toNat.sqrt:ℤ)+1:ℤ):ℝ)^2 := by
      rw [← he]
      exact_mod_cast (Nat.lt_succ_sqrt' _).le
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_right h₁ hu.le,
      mul_le_mul_of_nonneg_right h₂ hu.le]
  unfold Fixed.has Fixed.root fp
  push_cast
  refine ⟨Real.le_sqrt_of_sq_le ((hs _ hp).1.trans ha.1),
    Real.sqrt_le_iff.mpr ⟨by positivity,ha.2.trans ?_⟩⟩
  rw [div_pow]
  simpa only [Int.cast_add,Int.cast_one,Int.cast_natCast] using (hs _ hh).2

end Morse8
