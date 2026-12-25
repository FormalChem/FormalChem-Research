module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Universal

/-- The exterior particle-removal inequality uses packets of radius 1/Z.
    The coherent-state estimate concerns the expectation of the configuration energy. -/
structure MultiscaleScreeningInput (Z : ℝ) (N : ℕ) (K : ℝ) : Prop where
  lieb : (N : ℝ) ≤ 3 * Z
  energy_nonneg : 0 ≤ K
  coherent_energy : K ≤ 10^6 * (3 + Real.log Z) * Z^2
  exterior : Z ≤ (N : ℝ) - 1 → ∀ R : ℝ, 0 < R →
    (N : ℝ) - Z ≤ 1 + 6480 / R^3 + 8*N/(Z*R) +
      27*Real.sqrt (R*K) + Real.sqrt (14*N/R)

theorem MultiscaleScreeningInput.nonempty_witness :
    MultiscaleScreeningInput 1 2 0 := by
  refine ⟨by norm_num, le_rfl, by norm_num, ?_⟩
  intro _ R hR
  push_cast
  nlinarith only [show 0 ≤ (6480:ℝ)/R^3 by positivity,
    show 0 ≤ 8*2/(1*R) by positivity, Real.sqrt_nonneg (14*2/R),
    Real.sqrt_nonneg (R*0)]

private theorem screening_at_scale {Z K T c : ℝ} {N : ℕ}
    (inp : MultiscaleScreeningInput Z N K) (hz : 1 ≤ Z)
    (ht : 1 ≤ T) (hZ : Z ≤ T^5) (hc : 0 ≤ c) (hk : K ≤ c^2*T^7) :
    (N : ℝ) ≤ Z + (1+6480+24+27*c+7)*T^3 := by
  have hT : 0 < T := by linarith
  have hzp : 0 < Z := by linarith
  have hu : 1 ≤ T^3 := one_le_pow₀ ht
  have ht3 : T ≤ T^3 := by simpa using pow_le_pow_right₀ ht (by decide : 1 ≤ 3)
  by_cases hb : Z ≤ (N : ℝ)-1
  · have h := inp.exterior hb (1/T) (by positivity)
    have hk' : Real.sqrt (1/T*K) ≤ c*T^3 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [one_div_mul_eq_div, div_le_iff₀ hT]
      linarith only [hk]
    have hn : Real.sqrt (14*N/(1/T)) ≤ 7*T^3 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      rw [div_div_eq_mul_div, div_one]
      nlinarith only [mul_le_mul_of_nonneg_right inp.lieb hT.le,
        mul_le_mul_of_nonneg_right hZ hT.le, pow_nonneg hT.le 6]
    have hd : 8*N/(Z*(1/T)) ≤ 24*T := by
      apply (div_le_iff₀ (by positivity)).mpr
      field_simp
      linarith only [inp.lieb]
    rw [div_pow, one_pow, div_div_eq_mul_div, div_one] at h
    nlinarith only [h, hk', hn, hd, hu, ht3]
  · nlinarith only [show (N:ℝ)-1 < Z from lt_of_not_ge hb, hu, mul_nonneg hc (pow_nonneg hT.le 3)]

theorem explicit_sublinear_log_bound {Z K : ℝ} {N : ℕ} (hz : 1 ≤ Z)
    (inp : MultiscaleScreeningInput Z N K) :
    (N : ℝ) ≤ Z + 33512 * Z ^ ((6 : ℝ)/7) * (3+Real.log Z)^((3 : ℝ)/7) := by
  let m := 3+Real.log Z
  have hm : 1 ≤ m := by dsimp [m]; linarith [Real.log_nonneg hz]
  have hzp : 0 < Z := by linarith
  have hmp : 0 < m := by linarith
  let T := Z^((2:ℝ)/7)*m^((1:ℝ)/7)
  have tp (n : ℕ) : T^n = Z^((2:ℝ)/7*n)*m^((1:ℝ)/7*n) := by
    simp [T, mul_pow, ← Real.rpow_mul_natCast hzp.le, ← Real.rpow_mul_natCast hmp.le]
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hz (by norm_num)) (Real.one_le_rpow hm (by norm_num))
  have hZ : Z ≤ T^5 := by
    rw [tp]
    calc
      Z = Z^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ Z^((2:ℝ)/7*(5:ℕ)) := Real.rpow_le_rpow_of_exponent_le hz (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hm (by norm_num))
  have hk : K ≤ (1000:ℝ)^2*T^7 := by
    rw [tp]
    norm_num
    linarith only [inp.coherent_energy]
  have h := screening_at_scale inp hz hT hZ (by norm_num : (0:ℝ) ≤ 1000) hk
  rw [tp] at h
  convert h using 1
  norm_num [m]
  ring

theorem explicit_sublinear_power_bound {Z K : ℝ} {N : ℕ} (hz : 1 ≤ Z)
    (inp : MultiscaleScreeningInput Z N K) :
    (N : ℝ) ≤ Z + 87512 * Z ^ ((19 : ℝ)/21) := by
  have hzp : 0 < Z := by linarith
  let T := Z^((19:ℝ)/63)
  have tp (n : ℕ) : T^n = Z^((19:ℝ)/63*n) := (Real.rpow_mul_natCast hzp.le _ _).symm
  have hT : 1 ≤ T := Real.one_le_rpow hz (by norm_num)
  have hZ : Z ≤ T^5 := by
    rw [tp, ← Real.rpow_one Z] at ⊢
    nth_rw 2 [Real.rpow_one]
    exact Real.rpow_le_rpow_of_exponent_le hz (by norm_num)
  have hm : 3+Real.log Z ≤ 9*Z^((1:ℝ)/9) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hzp ((1:ℝ)/9))
    rw [Real.log_rpow hzp] at h
    linarith
  have hk : K ≤ (3000:ℝ)^2*T^7 := by
    rw [tp, show (19:ℝ)/63*(7:ℕ) = (1:ℝ)/9+2 by norm_num,
      Real.rpow_add hzp, Real.rpow_two]
    nlinarith only [inp.coherent_energy, mul_le_mul_of_nonneg_right hm (sq_nonneg Z)]
  have h := screening_at_scale inp hz hT hZ (by norm_num : (0:ℝ) ≤ 3000) hk
  rw [tp] at h
  convert h using 1
  norm_num

/-- Normalized HPS mean-field, kinetic and Lieb estimates.
    A is the interaction contribution before introducing the smearing radius. -/
structure HPSMomentInput (Z : ℝ) (N : ℕ) (β A a b kinetic : ℝ) : Prop where
  lieb : (N:ℝ) < 2*Z+1
  meanfield : ∀ r : ℝ, 0 < r → r ≤ 1/3 →
    β*N ≤ (1+a*r^2)*A + (1+b*r^2)/r
  kinetic_bound : A < Z + kinetic*Z*(N:ℝ)^(-(2:ℝ)/3)

structure HPSAtomInputS4 (Z : ℝ) (N : ℕ) (β A : ℝ) : Prop extends
    HPSMomentInput Z N β A (28/15) (4/3) (358/125)

structure HPSAtomInputS43 (Z : ℝ) (N : ℕ) (β A : ℝ) : Prop extends
    HPSMomentInput Z N β A (193469/90000) (43/30) (104357/31250)

private theorem moment_witness {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < k) :
    HPSMomentInput 2 2 1 2 a b k := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro r hr _
    push_cast
    linarith only [show 0 ≤ a*r^2 by positivity, show 0 ≤ (1+b*r^2)/r by positivity]
  · push_cast
    linarith only [show 0 < k*2*(2:ℝ)^(-(2:ℝ)/3) by positivity]

theorem HPSAtomInputS4.nonempty_witness : HPSAtomInputS4 2 2 1 2 :=
  ⟨moment_witness (by norm_num) (by norm_num) (by norm_num)⟩

theorem HPSAtomInputS43.nonempty_witness : HPSAtomInputS43 2 2 1 2 :=
  ⟨moment_witness (by norm_num) (by norm_num) (by norm_num)⟩

private theorem finite_charge {Z β A a b k κ c y₀ B : ℝ} {N : ℕ}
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

theorem fermion_ionization_s40_Z1 {Z β A : ℝ} {N : ℕ} (hz : 1 ≤ Z)
    (inp : HPSAtomInputS4 Z N β A) (hβ : 94191/100000 ≤ β) :
    (N:ℝ) < (100000/94191:ℝ)*Z + (147/25:ℝ)*Z^((1:ℝ)/3) := by
  convert finite_charge (c := 11/20) (y₀ := 241/100) (B := 147/25) hz hβ
    inp.toHPSMomentInput (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) using 1
  norm_num

theorem fermion_ionization_s43_Z1 {Z β A : ℝ} {N : ℕ} (hz : 1 ≤ Z)
    (inp : HPSAtomInputS43 Z N β A) (hβ : 94657/100000 ≤ β) :
    (N:ℝ) < (100000/94657:ℝ)*Z + (162/25:ℝ)*Z^((1:ℝ)/3) := by
  convert finite_charge (c := 53/100) (y₀ := 253/100) (B := 162/25) hz hβ
    inp.toHPSMomentInput (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) using 1
  norm_num

end AtomicIonization.Universal
