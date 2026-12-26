module

public import FormalChemResearch.UniversalIonization.Screening.HPSAlgebraS4

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Universal

/-- HPS mean-field and kinetic input at the four-channel exponent `s = 89/20`.
    The off-diagonal `r²` ratio is `a = 184147/80000`, the diagonal ratio is
    `b = s/3 = 89/60`, and the kinetic majorant is `k = 448753/125000`; these
    are the exact rational constants produced by `probes/universal_slope_3ch/finite_z.py`
    at `s = 89/20`, `κ = 94807/100000`. -/
structure HPSAtomInputS445 (Z : ℝ) (N : ℕ) (β A : ℝ) : Prop extends
    HPSMomentInput Z N β A (184147/80000) (89/60) (448753/125000)

private theorem moment_witness_s445 {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k) :
    HPSMomentInput 2 2 1 2 a b k := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro r hr _
    push_cast
    linarith only [show 0 ≤ a*r^2 by positivity, show 0 ≤ (1+b*r^2)/r by positivity]
  · push_cast
    linarith only [show 0 < k*2*(2:ℝ)^(-(2:ℝ)/3) by positivity]

theorem HPSAtomInputS445.nonempty_witness : HPSAtomInputS445 2 2 1 2 :=
  ⟨moment_witness_s445 (by norm_num) (by norm_num) (by norm_num)⟩

/-- The finite-charge reduction of the HPS mean-field bound: a mu-mean-field and
    kinetic estimate at charge `Z` forces the fermionic particle count below
    `Z/κ + B Z^{1/3}`. This is the same algebraic reduction used for the
    `s=4.3` certificate, restated here so the `s = 89/20` module is
    self-contained (the `s=4.3` proof tool is `private`). -/
private theorem finite_charge_s445 {Z β A a b k κ c y₀ B : ℝ} {N : ℕ}
    (hz : 1 ≤ Z) (hβ : κ ≤ β) (inp : HPSMomentInput Z N β A a b k)
    (hκ : 0 < κ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hc : 0 < c) (hy₀ : 1 ≤ y₀) (hr₀ : 3*c ≤ y₀)
    (hmono : 1 ≤ 2*(2-1/κ)) (hB : 0 < B)
    (hsmall : (2-1/κ)*y₀^2+1/y₀ ≤ B)
    (hlarge : let d := k*(1+2*κ)/3
              d+a*c^2+1/c+(b*c+d*a*c^2)/y₀^2 ≤ κ*B) :
    (N:ℝ) < 1/κ*Z + B*Z^((1:ℝ)/3) := by
  let y := Z^((1:ℝ)/3)
  have hy : 1 ≤ y := Real.one_le_rpow hz (by norm_num)
  have hyp : 0 < y := by linarith
  have hzp : 0 < Z := by linarith
  have hy₀p : 0 < y₀ := by linarith
  have hy3 : y^3 = Z := by
    dsimp [y]
    rw [← Real.rpow_mul_natCast hzp.le]
    norm_num
  change (N:ℝ) < 1/κ*Z+B*y
  by_cases hN : (N:ℝ) ≤ 1/κ*Z
  · exact hN.trans_lt (lt_add_of_pos_right _ (mul_pos hB hyp))
  by_cases hs : y ≤ y₀
  · let v := 2-1/κ
    have hv : 1 ≤ 2*v := hmono
    have hm : v*y^2+1/y ≤ v*y₀^2+1/y₀ := by
      have hprod : 1 ≤ y*y₀ := one_le_mul_of_one_le_of_one_le hy hy₀
      have hfac : 1 ≤ v*(y+y₀)*(y*y₀) := by
        apply one_le_mul_of_one_le_of_one_le _ hprod
        nlinarith only [mul_nonneg (show 0 ≤ v by linarith) (show 0 ≤ y+y₀-2 by linarith), hv]
      have hm := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hfac)
      field_simp
      linarith only [hm]
    have h1 : (v*y^2+1/y)*y ≤ B*y := mul_le_mul_of_nonneg_right (hm.trans hsmall) hyp.le
    dsimp [v] at h1
    rw [add_mul, one_div_mul_cancel hyp.ne'] at h1
    rw [← hy3]
    linarith only [h1, show (N:ℝ) < 2*y^3+1 by simpa [hy3] using inp.lieb]
  let d := k*(1+2*κ)/3
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hnp : 0 < (N:ℝ) := lt_trans (by positivity : 0 < 1/κ*Z) (lt_of_not_ge hN)
  let n := (N:ℝ)^((1:ℝ)/3)
  have hn : 0 < n := Real.rpow_pos_of_pos hnp _
  have hn3 : n^3 = (N:ℝ) := by
    dsimp [n]
    rw [← Real.rpow_mul_natCast hnp.le]
    norm_num
  have hne : (N:ℝ)^(-(2:ℝ)/3) = 1/n^2 := by
    rw [neg_div, Real.rpow_neg hnp.le, one_div]
    congr 1
    dsimp [n]
    rw [← Real.rpow_mul_natCast hnp.le]
    norm_num
  have hratio : 3*y^2 ≤ (1+2*κ)*n^2 := by
    have hcubic : y^3 ≤ κ*n^3 := by
      rw [hy3, hn3]
      have h := (lt_of_not_ge hN)
      rw [one_div_mul_eq_div, div_lt_iff₀ hκ] at h
      linarith
    have hsum := mul_nonneg (sq_nonneg (n-y)) (show 0 ≤ n+2*y by linarith)
    have h1 : 3*y^2*n ≤ (1+2*κ)*n^2*n := by nlinarith only [hcubic, hsum]
    exact le_of_mul_le_mul_right h1 hn
  have hA : A < Z+d*y := by
    have h := inp.kinetic_bound
    rw [hne] at h
    apply h.trans_le
    apply add_le_add_right
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (sq_pos_of_pos hn)]
    dsimp [d]
    rw [← hy3]
    nlinarith only [mul_nonneg (mul_nonneg hk hyp.le) (sub_nonneg.mpr hratio)]
  let r := c/y
  have hr : 0 < r := div_pos hc hyp
  have hr1 : r ≤ 1/3 := by
    apply (div_le_iff₀ hyp).mpr
    linarith only [lt_of_not_ge hs, hr₀]
  have h1 := (mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg N)).trans (inp.meanfield r hr hr1)
  have h2 := mul_lt_mul_of_pos_left hA (show 0 < 1+a*r^2 by positivity)
  have hm : κ*N < (1+a*r^2)*(Z+d*y)+(1+b*r^2)/r := by linarith only [h1,h2]
  have he : (1+a*r^2)*(Z+d*y)+(1+b*r^2)/r =
      Z + (d+a*c^2+1/c+(b*c+d*a*c^2)/y^2)*y := by
    rw [← hy3]
    dsimp [r]
    field_simp
    ring
  have hfrac : (b*c+d*a*c^2)/y^2 ≤ (b*c+d*a*c^2)/y₀^2 := by
    gcongr
    exact le_of_lt (lt_of_not_ge hs)
  have hh : d+a*c^2+1/c+(b*c+d*a*c^2)/y^2 ≤ κ*B := by
    exact (add_le_add_right hfrac _).trans hlarge
  rw [he] at hm
  have h3 := mul_le_mul_of_nonneg_right hh hyp.le
  have h4 : (N:ℝ) < (Z+κ*(B*y))/κ := (lt_div_iff₀ hκ).mpr (by linarith only [hm,h3])
  convert h4 using 1
  field_simp

/-- Four-channel universal slope record at `s = 89/20`: a mean-field atom at
    charge `Z ≥ 1` with `β ≥ 94807/100000` has fewer than
    `(100000/94807) Z + (34/5) Z^{1/3}` fermions. -/
theorem fermion_ionization_s445_Z1 {Z β A : ℝ} {N : ℕ} (hz : 1 ≤ Z)
    (inp : HPSAtomInputS445 Z N β A) (hβ : 94807/100000 ≤ β) :
    (N : ℝ) < (100000 / 94807 : ℝ) * Z + (34 / 5 : ℝ) * Z ^ ((1 : ℝ) / 3) := by
  convert finite_charge_s445 (c := 51/100) (y₀ := 13/5) (B := 34/5) hz hβ
    inp.toHPSMomentInput (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) using 1
  norm_num

end AtomicIonization.Universal
