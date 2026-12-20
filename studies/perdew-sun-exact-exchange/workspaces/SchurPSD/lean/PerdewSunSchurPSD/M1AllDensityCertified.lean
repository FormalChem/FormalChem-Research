import PerdewSunSchurPSD.M1AllDensityMaster
import PerdewSunSchurPSD.M1CertData

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ENNReal
noncomputable section

namespace PerdewSunSchurPSD

/-! ## Section 1: Soundness of pure-`Nat` fixed-point interval arithmetic (`unit = 2^40`) -/

section IntervalSoundness

open M1Interval

private abbrev U : ℝ := (unit : ℝ)

private def NHas (b : NBox) (x : ℝ) : Prop :=
  (b.lo : ℝ) ≤ x * U ∧ x * U ≤ (b.hi : ℝ)

private def SHas (s : SBox) (x : ℝ) : Prop :=
  (s.loP : ℝ) - (s.loN : ℝ) ≤ x * U ∧ x * U ≤ (s.hiP : ℝ) - (s.hiN : ℝ)

private theorem U_pos : (0 : ℝ) < U := by norm_num [U, unit]
private theorem unit_pos : 0 < unit := by decide
private theorem u2_eq : u2 = unit * unit := by decide
private theorem u3_eq : u3 = u2 * unit := by decide
private theorem u4_eq : u4 = u2 * u2 := by decide
private theorem u5_eq : u5 = u4 * unit := by decide
private theorem u7_eq : u7 = u4 * u3 := by decide
private theorem u15_eq : u15 = u7 * u7 * unit := by decide
private theorem u2_pos : 0 < u2 := by rw [u2_eq]; exact Nat.mul_pos unit_pos unit_pos
private theorem u3_pos : 0 < u3 := by rw [u3_eq]; exact Nat.mul_pos u2_pos unit_pos
private theorem u4_pos : 0 < u4 := by rw [u4_eq]; exact Nat.mul_pos u2_pos u2_pos
private theorem u5_pos : 0 < u5 := by rw [u5_eq]; exact Nat.mul_pos u4_pos unit_pos
private theorem u7_pos : 0 < u7 := by rw [u7_eq]; exact Nat.mul_pos u4_pos u3_pos
private theorem u15_pos : 0 < u15 := by rw [u15_eq]; exact Nat.mul_pos (Nat.mul_pos u7_pos u7_pos) unit_pos

private theorem u2_cast : (u2 : ℝ) = U ^ 2 := by
  rw [u2_eq]; push_cast; change U * U = U ^ 2; ring
private theorem u3_cast : (u3 : ℝ) = U ^ 3 := by
  rw [u3_eq]; push_cast; rw [u2_cast]; change U ^ 2 * U = U ^ 3; ring
private theorem u4_cast : (u4 : ℝ) = U ^ 4 := by
  rw [u4_eq]; push_cast; rw [u2_cast]; ring
private theorem u5_cast : (u5 : ℝ) = U ^ 5 := by
  rw [u5_eq]; push_cast; rw [u4_cast]; change U ^ 4 * U = U ^ 5; ring
private theorem u7_cast : (u7 : ℝ) = U ^ 7 := by
  rw [u7_eq]; push_cast; rw [u4_cast, u3_cast]; ring
private theorem u15_cast : (u15 : ℝ) = U ^ 15 := by
  rw [u15_eq]; push_cast; rw [u7_cast]; change U ^ 7 * U ^ 7 * U = U ^ 15; ring

private theorem list_mul_sum (a : ℝ) (l : List ℝ) : a * l.sum = (l.map (a * ·)).sum := by
  induction l with
  | nil => simp
  | cons x rest ih => simp [mul_add, ih]

private theorem nat_div_floor (n d : ℕ) : ((n / d : ℕ) : ℝ) * (d : ℝ) ≤ (n : ℝ) := by
  exact_mod_cast Nat.div_mul_le_self n d

private theorem nat_div_ceil (n d : ℕ) (hd : 0 < d) :
    (n : ℝ) ≤ (((n + d - 1) / d : ℕ) : ℝ) * (d : ℝ) := by
  have h1 : d * ((n + d - 1) / d) + (n + d - 1) % d = n + d - 1 := Nat.div_add_mod (n + d - 1) d
  have h2 : (n + d - 1) % d ≤ d - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt (n + d - 1) hd)
  have h3 : n ≤ d * ((n + d - 1) / d) := by omega
  rw [mul_comm]
  exact_mod_cast h3

private theorem nat_mul_div_unit_floor (a b : ℕ) :
    ((a * b / unit : ℕ) : ℝ) / U ≤ ((a : ℝ) / U) * ((b : ℝ) / U) := by
  have hf : ((a * b / unit : ℕ) : ℝ) * U ≤ (a : ℝ) * (b : ℝ) := by
    simpa [U] using nat_div_floor (a * b) unit
  rw [div_mul_div_comm, div_le_div_iff₀ U_pos (mul_pos U_pos U_pos), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hf U_pos.le

private theorem nat_mul_div_unit_ceil (a b : ℕ) :
    ((a : ℝ) / U) * ((b : ℝ) / U) ≤ (((a * b + unitM1) / unit : ℕ) : ℝ) / U := by
  have hm : a * b + unitM1 = a * b + unit - 1 := by unfold unit unitM1; omega
  have hc : (a : ℝ) * (b : ℝ) ≤ (((a * b + unit - 1) / unit : ℕ) : ℝ) * U := by
    simpa [U] using nat_div_ceil (a * b) unit unit_pos
  rw [hm, div_mul_div_comm, div_le_div_iff₀ (mul_pos U_pos U_pos) U_pos, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc U_pos.le

private theorem nat_mul_div_c_unit_ceil (a b c : ℕ) (hc_pos : 0 < c) :
    ((a : ℝ) / U) * ((b : ℝ) / U) / (c : ℝ) ≤ (((a * b + c * unit - 1) / (c * unit) : ℕ) : ℝ) / U := by
  have hcr : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  have hc : (a : ℝ) * (b : ℝ) ≤ (((a * b + c * unit - 1) / (c * unit) : ℕ) : ℝ) * ((c : ℝ) * U) := by
    have := nat_div_ceil (a * b) (c * unit) (Nat.mul_pos hc_pos unit_pos)
    push_cast at this; simpa [U] using this
  have hL : ((a : ℝ) / U) * ((b : ℝ) / U) / (c : ℝ) = ((a : ℝ) * (b : ℝ)) / (U * ((c : ℝ) * U)) := by
    field_simp [U_pos.ne', hcr.ne']
  rw [hL, div_le_div_iff₀ (mul_pos U_pos (mul_pos hcr U_pos)) U_pos]
  rw [show (((a * b + c * unit - 1) / (c * unit) : ℕ) : ℝ) * (U * ((c : ℝ) * U)) =
      ((((a * b + c * unit - 1) / (c * unit) : ℕ) : ℝ) * ((c : ℝ) * U)) * U by ring]
  exact mul_le_mul_of_nonneg_right hc U_pos.le

private theorem nat_sub_ge (a b : ℕ) : (a : ℝ) - (b : ℝ) ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h]; simp; exact_mod_cast h

private theorem nat_sub_pair_eq (p n : ℕ) :
    ((p - n : ℕ) : ℝ) - ((n - p : ℕ) : ℝ) = (p : ℝ) - (n : ℝ) := by
  rcases le_total n p with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; simp
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; simp

private theorem nhas_nonneg {b : NBox} {x : ℝ} (h : NHas b x) : 0 ≤ x := by
  have h0 : (0 : ℝ) ≤ (b.lo : ℝ) := Nat.cast_nonneg _
  nlinarith [h.1, U_pos]

private theorem nhas_pt (n : ℕ) : NHas ⟨n, n⟩ ((n : ℝ) / U) := by
  simp [NHas, div_mul_cancel₀ _ U_pos.ne']

private theorem nhas_mono {a b : NBox} {x : ℝ} (hx : NHas a x)
    (hlo : b.lo ≤ a.lo) (hhi : a.hi ≤ b.hi) : NHas b x :=
  ⟨(by exact_mod_cast hlo : (b.lo : ℝ) ≤ a.lo).trans hx.1,
   hx.2.trans (by exact_mod_cast hhi)⟩

private theorem nhas_add {a b : NBox} {x y : ℝ} (hx : NHas a x) (hy : NHas b y) :
    NHas (a.add b) (x + y) := by
  unfold NHas NBox.add at *
  push_cast
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

private theorem nhas_scale (k : ℕ) {a : NBox} {x : ℝ} (hx : NHas a x) :
    NHas (a.scale k) ((k : ℝ) * x) := by
  unfold NHas NBox.scale at *
  push_cast
  rw [mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg _),
         mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg _)⟩

private theorem nhas_mul {a b : NBox} {x y : ℝ} (hx : NHas a x) (hy : NHas b y) :
    NHas (a.mul b) (x * y) := by
  have hx0 : 0 ≤ x * U := (Nat.cast_nonneg _).trans hx.1
  have hy0 : 0 ≤ y * U := (Nat.cast_nonneg _).trans hy.1
  have hxy : x * y * U * U = (x * U) * (y * U) := by ring
  unfold NHas NBox.mul
  constructor
  · apply le_of_mul_le_mul_right _ U_pos
    have h1 := nat_div_floor (a.lo * b.lo) unit
    have h2 : (a.lo : ℝ) * (b.lo : ℝ) ≤ (x * U) * (y * U) :=
      mul_le_mul hx.1 hy.1 (Nat.cast_nonneg _) hx0
    push_cast at h1
    linarith [h1, h2, hxy]
  · apply le_of_mul_le_mul_right _ U_pos
    have h1 := nat_div_ceil (a.hi * b.hi) unit unit_pos
    have hm : a.hi * b.hi + unitM1 = a.hi * b.hi + unit - 1 := by
      unfold unit unitM1; omega
    rw [hm]
    have h2 : (x * U) * (y * U) ≤ (a.hi : ℝ) * (b.hi : ℝ) :=
      mul_le_mul hx.2 hy.2 hy0 (hx0.trans hx.2)
    push_cast at h1
    linarith [h1, h2, hxy]

private theorem nhas_divNat {a : NBox} {x : ℝ} (hx : NHas a x) {k : ℕ} (hk : 0 < k) :
    NHas (a.divNat k) (x / (k : ℝ)) := by
  have hkr : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  unfold NHas NBox.divNat
  rw [div_mul_eq_mul_div]
  constructor
  · rw [le_div_iff₀ hkr]
    exact (nat_div_floor a.lo k).trans hx.1
  · rw [div_le_iff₀ hkr]
    exact hx.2.trans (nat_div_ceil a.hi k hk)

private theorem nhas_recipGe1 {a : NBox} {x : ℝ} (hx : NHas a x) (h1 : 1 ≤ x) :
    NHas a.recipGe1 x⁻¹ := by
  have hxpos : 0 < x := by linarith
  have hu2 : (u2 : ℝ) = U * U := by rw [u2_cast]; ring
  unfold NHas NBox.recipGe1
  dsimp only
  set loD := if Nat.ble unit a.lo then a.lo else unit
  set hiD := if Nat.ble unit a.hi then a.hi else unit
  have hloD_pos : 0 < loD := by
    dsimp [loD]; split
    · rename_i h; exact lt_of_lt_of_le unit_pos (Nat.le_of_ble_eq_true h)
    · exact unit_pos
  have hhiD_pos : 0 < hiD := by
    dsimp [hiD]; split
    · rename_i h; exact lt_of_lt_of_le unit_pos (Nat.le_of_ble_eq_true h)
    · exact unit_pos
  have hloD_le : (loD : ℝ) ≤ x * U := by
    dsimp [loD]; split
    · exact hx.1
    · nlinarith [U_pos]
  have hhiD_ge : x * U ≤ (hiD : ℝ) := by
    dsimp [hiD]; split
    · exact hx.2
    · rename_i h
      have hlt : a.hi < unit := Nat.lt_of_not_le fun hc => h (Nat.ble_eq_true_of_le hc)
      exact hx.2.trans (by exact_mod_cast hlt.le)
  rw [inv_mul_eq_div]
  constructor
  · rw [le_div_iff₀ hxpos]
    apply le_of_mul_le_mul_right _ U_pos
    have hf := nat_div_floor u2 hiD
    rw [hu2] at hf
    have hmul : ((u2 / hiD : ℕ) : ℝ) * (x * U) ≤ ((u2 / hiD : ℕ) : ℝ) * (hiD : ℝ) :=
      mul_le_mul_of_nonneg_left hhiD_ge (Nat.cast_nonneg _)
    nlinarith [hf, hmul]
  · rw [div_le_iff₀ hxpos]
    apply le_of_mul_le_mul_right _ U_pos
    have hc := nat_div_ceil u2 loD hloD_pos
    rw [hu2] at hc
    have hmul : (((u2 + loD - 1) / loD : ℕ) : ℝ) * (loD : ℝ) ≤
        (((u2 + loD - 1) / loD : ℕ) : ℝ) * (x * U) :=
      mul_le_mul_of_nonneg_left hloD_le (Nat.cast_nonneg _)
    nlinarith [hc, hmul]

private theorem shas_norm {s : SBox} {x : ℝ} : SHas s.norm x ↔ SHas s x := by
  unfold SHas SBox.norm
  simp only [nat_sub_pair_eq]

private theorem shas_subNBox {p n : NBox} {x y : ℝ} (hx : NHas p x) (hy : NHas n y) :
    SHas (SBox.subNBox p n) (x - y) := by
  rw [SBox.subNBox, shas_norm]
  unfold SHas
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

private theorem shas_add {a b : SBox} {x y : ℝ} (hx : SHas a x) (hy : SHas b y) :
    SHas (a.add b) (x + y) := by
  unfold SHas SBox.add at *
  push_cast
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

private theorem shas_sub {a b : SBox} {x y : ℝ} (hx : SHas a x) (hy : SHas b y) :
    SHas (a.sub b) (x - y) := by
  unfold SHas SBox.sub at *
  push_cast
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

private theorem shas_mulNBoxRaw {a : NBox} {s : SBox} {x y : ℝ}
    (hx : NHas a x) (hy : SHas s y) :
    SHas (SBox.mulNBoxRaw a s) (x * y) := by
  have hx0 : 0 ≤ x := nhas_nonneg hx
  have h1 : ((a.lo * s.loP / unit : ℕ) : ℝ) * U ≤ (a.lo : ℝ) * (s.loP : ℝ) := by
    simpa [U] using nat_div_floor (a.lo * s.loP) unit
  have h2 : (a.hi : ℝ) * (s.loN : ℝ) ≤ (((a.hi * s.loN + unitM1) / unit : ℕ) : ℝ) * U := by
    have hm : a.hi * s.loN + unitM1 = a.hi * s.loN + unit - 1 := by unfold unit unitM1; omega
    rw [hm]; simpa [U] using nat_div_ceil (a.hi * s.loN) unit unit_pos
  have h3 : (a.hi : ℝ) * (s.hiP : ℝ) ≤ (((a.hi * s.hiP + unitM1) / unit : ℕ) : ℝ) * U := by
    have hm : a.hi * s.hiP + unitM1 = a.hi * s.hiP + unit - 1 := by unfold unit unitM1; omega
    rw [hm]; simpa [U] using nat_div_ceil (a.hi * s.hiP) unit unit_pos
  have h4 : ((a.lo * s.hiN / unit : ℕ) : ℝ) * U ≤ (a.lo : ℝ) * (s.hiN : ℝ) := by
    simpa [U] using nat_div_floor (a.lo * s.hiN) unit
  unfold SHas SBox.mulNBoxRaw
  constructor
  · apply le_of_mul_le_mul_right _ U_pos
    have hmul : (x * U) * ((s.loP : ℝ) - (s.loN : ℝ)) ≤ (x * U) * (y * U) :=
      mul_le_mul_of_nonneg_left hy.1 (mul_nonneg hx0 U_pos.le)
    have hlo : (a.lo : ℝ) * (s.loP : ℝ) ≤ (x * U) * (s.loP : ℝ) :=
      mul_le_mul_of_nonneg_right hx.1 (Nat.cast_nonneg _)
    have hhi : (x * U) * (s.loN : ℝ) ≤ (a.hi : ℝ) * (s.loN : ℝ) :=
      mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg _)
    nlinarith [h1, h2, hmul, hlo, hhi]
  · apply le_of_mul_le_mul_right _ U_pos
    have hmul : (x * U) * (y * U) ≤ (x * U) * ((s.hiP : ℝ) - (s.hiN : ℝ)) :=
      mul_le_mul_of_nonneg_left hy.2 (mul_nonneg hx0 U_pos.le)
    have hhi : (x * U) * (s.hiP : ℝ) ≤ (a.hi : ℝ) * (s.hiP : ℝ) :=
      mul_le_mul_of_nonneg_right hx.2 (Nat.cast_nonneg _)
    have hlo : (a.lo : ℝ) * (s.hiN : ℝ) ≤ (x * U) * (s.hiN : ℝ) :=
      mul_le_mul_of_nonneg_right hx.1 (Nat.cast_nonneg _)
    nlinarith [h3, h4, hmul, hhi, hlo]

private theorem sqrtHint_pos (r : ℕ) : 0 < sqrtHint r := by
  unfold sqrtHint; exact Nat.succ_pos _

private theorem sqrtNatLo_le (r : ℕ) :
    (sqrtNatLo r : ℝ) ≤ Real.sqrt ((r : ℝ) / U) * U := by
  unfold sqrtNatLo
  split
  · simp; positivity
  · dsimp only
    set s := sqrtHint r
    set q := (r * unit) / s
    have hs : 0 < (s : ℝ) := by exact_mod_cast sqrtHint_pos r
    have hsq : (Real.sqrt ((r : ℝ) / U) * U) ^ 2 = (r : ℝ) * U := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) U_pos.le)]
      field_simp [U_pos.ne']
    have hqs : (q : ℝ) * (s : ℝ) ≤ (r : ℝ) * U := by
      simpa [U] using nat_div_floor (r * unit) s
    split
    · rename_i hle
      have hsq' : (s : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hle
      have hss : (s : ℝ) ^ 2 ≤ (Real.sqrt ((r : ℝ) / U) * U) ^ 2 := by nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) U_pos.le) hss
    · rename_i hgt
      have hqs' : (q : ℝ) ≤ (s : ℝ) := by
        exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_le fun hc => hgt (Nat.ble_eq_true_of_le hc))
      have hqq : (q : ℝ) ^ 2 ≤ (Real.sqrt ((r : ℝ) / U) * U) ^ 2 := by nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) U_pos.le) hqq

private theorem le_sqrtNatHi (r : ℕ) :
    Real.sqrt ((r : ℝ) / U) * U ≤ (sqrtNatHi r : ℝ) := by
  unfold sqrtNatHi
  split
  · rename_i h0
    have hr0 : r = 0 := Nat.eq_of_beq_eq_true h0
    simp [hr0]
  · dsimp only
    set s := sqrtHint r
    set q := (r * unit + s - 1) / s
    have hs_nat : 0 < s := sqrtHint_pos r
    have hsq : (Real.sqrt ((r : ℝ) / U) * U) ^ 2 = (r : ℝ) * U := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) U_pos.le)]
      field_simp [U_pos.ne']
    have hqs : (r : ℝ) * U ≤ (q : ℝ) * (s : ℝ) := by
      simpa [U] using nat_div_ceil (r * unit) s hs_nat
    split
    · rename_i hle
      have hsq' : (s : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hle
      have hqq : (Real.sqrt ((r : ℝ) / U) * U) ^ 2 ≤ (q : ℝ) ^ 2 := by nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (Nat.cast_nonneg _) hqq
    · rename_i hgt
      have hqs' : (q : ℝ) ≤ (s : ℝ) := by
        exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_le fun hc => hgt (Nat.ble_eq_true_of_le hc))
      have hss : (Real.sqrt ((r : ℝ) / U) * U) ^ 2 ≤ (s : ℝ) ^ 2 := by nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (Nat.cast_nonneg _) hss

private theorem nhas_root {a : NBox} {x : ℝ} (hx : NHas a x) :
    NHas a.root (Real.sqrt x) := by
  have hlo : (a.lo : ℝ) / U ≤ x := (div_le_iff₀ U_pos).2 hx.1
  have hhi : x ≤ (a.hi : ℝ) / U := (le_div_iff₀ U_pos).2 hx.2
  exact ⟨(sqrtNatLo_le a.lo).trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hlo) U_pos.le),
         (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hhi) U_pos.le).trans (le_sqrtNatHi a.hi)⟩

private theorem nonneg_of_deriv (f f' : ℝ → ℝ) (h0 : 0 ≤ f 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x ≥ 0, 0 ≤ f' x) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ f y := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hd x).deriv]; exact hf' x (interior_subset hx))
  exact h0.trans (hm (Set.mem_Ici.mpr le_rfl) hy hy)

private theorem exp_neg_alternating {y : ℝ} (hy : 0 ≤ y) :
    1 - y + y^2/2 - y^3/6 + y^4/24 - y^5/120 ≤ Real.exp (-y) ∧
    Real.exp (-y) ≤ 1 - y + y^2/2 - y^3/6 + y^4/24 - y^5/120 + y^6/720 := by
  have hneg (t : ℝ) : HasDerivAt (fun z : ℝ => -z) (-1) t := by
    have hd := (hasDerivAt_id' t).const_mul (-1 : ℝ)
    convert hd using 1
    · ext z; ring
    · ring
  have hexp (t : ℝ) : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-t)) t := by
    convert (hneg t).exp using 1; ring
  have hpow (n : ℕ) (c : ℝ) (t : ℝ) :
      HasDerivAt (fun z : ℝ => z ^ n / c) ((n : ℝ) * t ^ (n - 1) / c) t :=
    (hasDerivAt_pow n t).div_const c
  have h0 : ∀ x ≥ 0, 0 ≤ 1 - Real.exp (-x) := fun x hx => by
    linarith [Real.exp_le_one_iff.mpr (show -x ≤ 0 by linarith)]
  have h1 : ∀ x ≥ 0, 0 ≤ Real.exp (-x) - (1 - x) := fun x hx =>
    nonneg_of_deriv (fun t => Real.exp (-t) - (1 - t)) (fun t => 1 - Real.exp (-t)) (by norm_num)
      (fun t => by
        have hd := (hexp t).sub ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t))
        convert hd using 1; ring)
      h0 hx
  have h2 : ∀ x ≥ 0, 0 ≤ (1 - x + x^2/2) - Real.exp (-x) := fun x hx =>
    nonneg_of_deriv (fun t => (1 - t + t^2/2) - Real.exp (-t)) (fun t => Real.exp (-t) - (1 - t)) (by norm_num)
      (fun t => by
        have hd := (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).add (hpow 2 2 t)).sub (hexp t)
        convert hd using 1; norm_num; ring)
      h1 hx
  have h3 : ∀ x ≥ 0, 0 ≤ Real.exp (-x) - (1 - x + x^2/2 - x^3/6) := fun x hx =>
    nonneg_of_deriv (fun t => Real.exp (-t) - (1 - t + t^2/2 - t^3/6))
      (fun t => (1 - t + t^2/2) - Real.exp (-t)) (by norm_num)
      (fun t => by
        have hd := (hexp t).sub
          ((((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).add (hpow 2 2 t)).sub (hpow 3 6 t))
        convert hd using 1; norm_num; ring)
      h2 hx
  have h4 : ∀ x ≥ 0, 0 ≤ (1 - x + x^2/2 - x^3/6 + x^4/24) - Real.exp (-x) := fun x hx =>
    nonneg_of_deriv (fun t => (1 - t + t^2/2 - t^3/6 + t^4/24) - Real.exp (-t))
      (fun t => Real.exp (-t) - (1 - t + t^2/2 - t^3/6)) (by norm_num)
      (fun t => by
        have hd := (((((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).add (hpow 2 2 t)).sub
          (hpow 3 6 t)).add (hpow 4 24 t)).sub (hexp t)
        convert hd using 1; norm_num; ring)
      h3 hx
  have h5 : ∀ x ≥ 0, 0 ≤ Real.exp (-x) - (1 - x + x^2/2 - x^3/6 + x^4/24 - x^5/120) := fun x hx =>
    nonneg_of_deriv (fun t => Real.exp (-t) - (1 - t + t^2/2 - t^3/6 + t^4/24 - t^5/120))
      (fun t => (1 - t + t^2/2 - t^3/6 + t^4/24) - Real.exp (-t)) (by norm_num)
      (fun t => by
        have hd := (hexp t).sub
          ((((((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).add (hpow 2 2 t)).sub
            (hpow 3 6 t)).add (hpow 4 24 t)).sub (hpow 5 120 t))
        convert hd using 1; norm_num; ring)
      h4 hx
  have h6 : ∀ x ≥ 0, 0 ≤ (1 - x + x^2/2 - x^3/6 + x^4/24 - x^5/120 + x^6/720) - Real.exp (-x) := fun x hx =>
    nonneg_of_deriv (fun t => (1 - t + t^2/2 - t^3/6 + t^4/24 - t^5/120 + t^6/720) - Real.exp (-t))
      (fun t => Real.exp (-t) - (1 - t + t^2/2 - t^3/6 + t^4/24 - t^5/120)) (by norm_num)
      (fun t => by
        have hd := (((((((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id' t)).add (hpow 2 2 t)).sub
          (hpow 3 6 t)).add (hpow 4 24 t)).sub (hpow 5 120 t)).add (hpow 6 720 t)).sub (hexp t)
        convert hd using 1; norm_num; ring)
      h5 hx
  exact ⟨by linarith [h5 y hy], by linarith [h6 y hy]⟩

private theorem exp_neg_20_le : Real.exp (-20 : ℝ) ≤ (4096 : ℝ) / U := by
  have he1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he20 : (2718 / 1000 : ℝ) ^ 20 ≤ Real.exp 20 := by
    calc (2718 / 1000 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) he1 20
      _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
  have hnum : U ≤ (4096 : ℝ) * (2718 / 1000 : ℝ) ^ 20 := by norm_num [U, unit]
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) U_pos]
  nlinarith [he20, hnum]

private theorem pow_div_floor_le (a k c u_km1 : ℕ) (hc : 0 < c) (hk : 1 ≤ k)
    (hu : (u_km1 : ℝ) = U ^ (k - 1)) :
    ((Nat.pow a k / (c * u_km1) : ℕ) : ℝ) ≤ ((a : ℝ) / U) ^ k / (c : ℝ) * U := by
  have hpow : Nat.pow a k = a ^ k := rfl
  have hcr : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hf : ((a ^ k / (c * u_km1) : ℕ) : ℝ) * ((c : ℝ) * U ^ (k - 1)) ≤ (a : ℝ) ^ k := by
    have := nat_div_floor (a ^ k) (c * u_km1)
    push_cast at this
    rwa [hu] at this
  have hU : U ^ k = U ^ (k - 1) * U := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  have hEq : ((a : ℝ) / U) ^ k / (c : ℝ) * U = (a : ℝ) ^ k / ((c : ℝ) * U ^ (k - 1)) := by
    rw [div_pow, hU]; field_simp [U_pos.ne', hcr.ne']
  rw [hpow, hEq, le_div_iff₀ (mul_pos hcr (pow_pos U_pos _))]
  exact hf

private theorem pow_div_ceil_ge (a k c u_km1 : ℕ) (hc : 0 < c) (hu_pos : 0 < u_km1) (hk : 1 ≤ k)
    (hu : (u_km1 : ℝ) = U ^ (k - 1)) :
    ((a : ℝ) / U) ^ k / (c : ℝ) * U ≤ (((Nat.pow a k + c * u_km1 - 1) / (c * u_km1) : ℕ) : ℝ) := by
  have hpow : Nat.pow a k = a ^ k := rfl
  have hcr : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hce : (a : ℝ) ^ k ≤ (((a ^ k + c * u_km1 - 1) / (c * u_km1) : ℕ) : ℝ) * ((c : ℝ) * U ^ (k - 1)) := by
    have := nat_div_ceil (a ^ k) (c * u_km1) (Nat.mul_pos hc hu_pos)
    push_cast at this
    rwa [hu] at this
  have hU : U ^ k = U ^ (k - 1) * U := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  have hEq : ((a : ℝ) / U) ^ k / (c : ℝ) * U = (a : ℝ) ^ k / ((c : ℝ) * U ^ (k - 1)) := by
    rw [div_pow, hU]; field_simp [U_pos.ne', hcr.ne']
  rw [hpow, hEq, div_le_iff₀ (mul_pos hcr (pow_pos U_pos _))]
  exact hce

private theorem exp_neg_nat_lo_le (m : ℕ) :
    (expNegNatLo m : ℝ) ≤ Real.exp (-((m : ℝ) / U)) * U := by
  unfold expNegNatLo
  split
  · rename_i hm0
    have h0 : m = 0 := Nat.eq_of_beq_eq_true hm0
    simp [h0, U]
  split
  · simp; positivity
  · dsimp only
    set yh := (m + 127) / 128
    set posLo := unit + Nat.pow yh 2 / (2 * unit) + Nat.pow yh 4 / (24 * u3)
    set negHi := yh + (Nat.pow yh 3 + 6 * u2 - 1) / (6 * u2) + (Nat.pow yh 5 + 120 * u4 - 1) / (120 * u4)
    set lo0 := posLo - negHi
    set a := Nat.pow lo0 16 / u15
    have hyh_ge : ((m : ℝ) / U) / 128 ≤ (yh : ℝ) / U := by
      have hc := nat_div_ceil m 128 (by decide)
      have hm : m + 127 = m + 128 - 1 := by omega
      have hcy : (m : ℝ) ≤ (yh : ℝ) * 128 := by dsimp [yh]; rw [hm]; simpa using hc
      rw [div_div, div_le_div_iff₀ (mul_pos U_pos (by norm_num)) U_pos]
      rw [show (yh : ℝ) * (U * 128) = ((yh : ℝ) * 128) * U by ring]
      exact mul_le_mul_of_nonneg_right hcy U_pos.le
    set y : ℝ := (yh : ℝ) / U
    have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) U_pos.le
    have hp5 := (exp_neg_alternating hy0).1
    have hlo0_le : (lo0 : ℝ) / U ≤ Real.exp (-((m : ℝ) / U) / 128) := by
      have hexp_mono : Real.exp (-y) ≤ Real.exp (-((m : ℝ) / U) / 128) :=
        Real.exp_le_exp.mpr (by linarith)
      rcases le_total negHi posLo with hle | hlt
      · have hcast : (lo0 : ℝ) = (posLo : ℝ) - (negHi : ℝ) := Nat.cast_sub hle
        have h2 : ((Nat.pow yh 2 / (2 * unit) : ℕ) : ℝ) ≤ y^2 / 2 * U := by
          simpa [y] using pow_div_floor_le yh 2 2 unit (by decide) (by decide) (by simp [U])
        have h4 : ((Nat.pow yh 4 / (24 * u3) : ℕ) : ℝ) ≤ y^4 / 24 * U := by
          simpa [y] using pow_div_floor_le yh 4 24 u3 (by decide) (by decide) u3_cast
        have h3 : y^3 / 6 * U ≤ (((Nat.pow yh 3 + 6 * u2 - 1) / (6 * u2) : ℕ) : ℝ) := by
          simpa [y] using pow_div_ceil_ge yh 3 6 u2 (by decide) u2_pos (by decide) u2_cast
        have h5 : y^5 / 120 * U ≤ (((Nat.pow yh 5 + 120 * u4 - 1) / (120 * u4) : ℕ) : ℝ) := by
          simpa [y] using pow_div_ceil_ge yh 5 120 u4 (by decide) u4_pos (by decide) u4_cast
        have hpos_le : (posLo : ℝ) ≤ (1 + y^2/2 + y^4/24) * U := by
          simp only [posLo, Nat.cast_add]; change U + _ + _ ≤ _; linarith
        have hneg_ge : (y + y^3/6 + y^5/120) * U ≤ (negHi : ℝ) := by
          simp only [negHi, Nat.cast_add]
          have hyU : y * U = (yh : ℝ) := div_mul_cancel₀ _ U_pos.ne'
          linarith
        have hloU : (lo0 : ℝ) ≤ (1 - y + y^2/2 - y^3/6 + y^4/24 - y^5/120) * U := by linarith
        exact ((div_le_iff₀ U_pos).2 hloU).trans (hp5.trans hexp_mono)
      · have hz : lo0 = 0 := Nat.sub_eq_zero_of_le hlt
        rw [hz]; simp; positivity
    have ha_le : (a : ℝ) / U ≤ Real.exp (-((m : ℝ) / U) / 8) := by
      have h1 : (a : ℝ) / U ≤ ((lo0 : ℝ) / U) ^ 16 := by
        have hfl := pow_div_floor_le lo0 16 1 u15 (by decide) (by decide) u15_cast
        simp only [one_mul, Nat.cast_one, div_one] at hfl
        exact (div_le_iff₀ U_pos).2 hfl
      have h2 : ((lo0 : ℝ) / U) ^ 16 ≤ Real.exp (-((m : ℝ) / U) / 128) ^ 16 :=
        pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) U_pos.le) hlo0_le 16
      have h3 : Real.exp (-((m : ℝ) / U) / 128) ^ 16 = Real.exp (-((m : ℝ) / U) / 8) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      exact h1.trans (h2.trans_eq h3)
    have hres_le : ((Nat.pow a 8 / u7 : ℕ) : ℝ) / U ≤ Real.exp (-((m : ℝ) / U)) := by
      have h1 : ((Nat.pow a 8 / u7 : ℕ) : ℝ) / U ≤ ((a : ℝ) / U) ^ 8 := by
        have hfl := pow_div_floor_le a 8 1 u7 (by decide) (by decide) u7_cast
        simp only [one_mul, Nat.cast_one, div_one] at hfl
        exact (div_le_iff₀ U_pos).2 hfl
      have h2 : ((a : ℝ) / U) ^ 8 ≤ Real.exp (-((m : ℝ) / U) / 8) ^ 8 :=
        pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) U_pos.le) ha_le 8
      have h3 : Real.exp (-((m : ℝ) / U) / 8) ^ 8 = Real.exp (-((m : ℝ) / U)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      exact h1.trans (h2.trans_eq h3)
    exact (div_le_iff₀ U_pos).1 hres_le

private theorem le_exp_neg_nat_hi (m : ℕ) :
    Real.exp (-((m : ℝ) / U)) * U ≤ (expNegNatHi m : ℝ) := by
  unfold expNegNatHi
  split
  · rename_i hm0
    have h0 : m = 0 := Nat.eq_of_beq_eq_true hm0
    simp [h0, U]
  split
  · rename_i hm20
    have hge : (20 : ℝ) ≤ (m : ℝ) / U := by
      have hnat : 21990232555520 ≤ m := Nat.le_of_ble_eq_true hm20
      have hr : (21990232555520 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
      rw [le_div_iff₀ U_pos]; norm_num [U, unit] at hr ⊢; linarith
    have hexp : Real.exp (-((m : ℝ) / U)) ≤ Real.exp (-20 : ℝ) := Real.exp_le_exp.mpr (by linarith)
    have hle := hexp.trans exp_neg_20_le
    exact (le_div_iff₀ U_pos).1 hle
  · dsimp only
    set yl := m / 128
    set posHi := unit + (Nat.pow yl 2 + 2 * unit - 1) / (2 * unit)
      + (Nat.pow yl 4 + 24 * u3 - 1) / (24 * u3)
      + (Nat.pow yl 6 + 720 * u5 - 1) / (720 * u5)
    set negLo := yl + Nat.pow yl 3 / (6 * u2) + Nat.pow yl 5 / (120 * u4)
    set hi0 := if Nat.ble unit (posHi - negLo) then unit else posHi - negLo
    set a := (Nat.pow hi0 16 + u15 - 1) / u15
    set res := (Nat.pow a 8 + u7 - 1) / u7
    have hyl_le : (yl : ℝ) / U ≤ ((m : ℝ) / U) / 128 := by
      have hf : (yl : ℝ) * 128 ≤ (m : ℝ) := by simpa [yl] using nat_div_floor m 128
      rw [div_div, div_le_div_iff₀ U_pos (mul_pos U_pos (by norm_num))]
      rw [show (yl : ℝ) * (U * 128) = ((yl : ℝ) * 128) * U by ring]
      exact mul_le_mul_of_nonneg_right hf U_pos.le
    set y : ℝ := (yl : ℝ) / U
    have hy0 : 0 ≤ y := div_nonneg (Nat.cast_nonneg _) U_pos.le
    have hp6 := (exp_neg_alternating hy0).2
    have hhi0_ge : Real.exp (-((m : ℝ) / U) / 128) ≤ (hi0 : ℝ) / U := by
      have hexp_mono : Real.exp (-((m : ℝ) / U) / 128) ≤ Real.exp (-y) :=
        Real.exp_le_exp.mpr (by linarith)
      have hexp_le1 : Real.exp (-((m : ℝ) / U) / 128) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) U_pos.le)) (by norm_num))
      dsimp [hi0]; split
      · simp [U, div_self U_pos.ne', hexp_le1]
      · have h2 : y^2 / 2 * U ≤ (((Nat.pow yl 2 + 2 * unit - 1) / (2 * unit) : ℕ) : ℝ) := by
          simpa [y] using pow_div_ceil_ge yl 2 2 unit (by decide) unit_pos (by decide) (by simp [U])
        have h4 : y^4 / 24 * U ≤ (((Nat.pow yl 4 + 24 * u3 - 1) / (24 * u3) : ℕ) : ℝ) := by
          simpa [y] using pow_div_ceil_ge yl 4 24 u3 (by decide) u3_pos (by decide) u3_cast
        have h6 : y^6 / 720 * U ≤ (((Nat.pow yl 6 + 720 * u5 - 1) / (720 * u5) : ℕ) : ℝ) := by
          simpa [y] using pow_div_ceil_ge yl 6 720 u5 (by decide) u5_pos (by decide) u5_cast
        have h3 : ((Nat.pow yl 3 / (6 * u2) : ℕ) : ℝ) ≤ y^3 / 6 * U := by
          simpa [y] using pow_div_floor_le yl 3 6 u2 (by decide) (by decide) u2_cast
        have h5 : ((Nat.pow yl 5 / (120 * u4) : ℕ) : ℝ) ≤ y^5 / 120 * U := by
          simpa [y] using pow_div_floor_le yl 5 120 u4 (by decide) (by decide) u4_cast
        have hpos_ge : (1 + y^2/2 + y^4/24 + y^6/720) * U ≤ (posHi : ℝ) := by
          simp only [posHi, Nat.cast_add]; change _ ≤ U + _ + _ + _; linarith
        have hneg_le : (negLo : ℝ) ≤ (y + y^3/6 + y^5/120) * U := by
          simp only [negLo, Nat.cast_add]
          have hyU : y * U = (yl : ℝ) := div_mul_cancel₀ _ U_pos.ne'
          linarith
        have hdiff : (1 - y + y^2/2 - y^3/6 + y^4/24 - y^5/120 + y^6/720) * U ≤ ((posHi - negLo : ℕ) : ℝ) :=
          (by linarith : _ ≤ (posHi : ℝ) - (negLo : ℝ)).trans (nat_sub_ge posHi negLo)
        exact (hexp_mono.trans hp6).trans ((le_div_iff₀ U_pos).2 hdiff)
    have ha_ge : Real.exp (-((m : ℝ) / U) / 8) ≤ (a : ℝ) / U := by
      have h1 : ((hi0 : ℝ) / U) ^ 16 ≤ (a : ℝ) / U := by
        have hce := pow_div_ceil_ge hi0 16 1 u15 (by decide) u15_pos (by decide) u15_cast
        simp only [one_mul, Nat.cast_one, div_one] at hce
        exact (le_div_iff₀ U_pos).2 hce
      have h2 : Real.exp (-((m : ℝ) / U) / 128) ^ 16 ≤ ((hi0 : ℝ) / U) ^ 16 :=
        pow_le_pow_left₀ (Real.exp_pos _).le hhi0_ge 16
      have h3 : Real.exp (-((m : ℝ) / U) / 128) ^ 16 = Real.exp (-((m : ℝ) / U) / 8) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      exact h3.symm.le.trans (h2.trans h1)
    have hres_ge : Real.exp (-((m : ℝ) / U)) ≤ (res : ℝ) / U := by
      have h1 : ((a : ℝ) / U) ^ 8 ≤ (res : ℝ) / U := by
        have hce := pow_div_ceil_ge a 8 1 u7 (by decide) u7_pos (by decide) u7_cast
        simp only [one_mul, Nat.cast_one, div_one] at hce
        exact (le_div_iff₀ U_pos).2 hce
      have h2 : Real.exp (-((m : ℝ) / U) / 8) ^ 8 ≤ ((a : ℝ) / U) ^ 8 :=
        pow_le_pow_left₀ (Real.exp_pos _).le ha_ge 8
      have h3 : Real.exp (-((m : ℝ) / U) / 8) ^ 8 = Real.exp (-((m : ℝ) / U)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      exact h3.symm.le.trans (h2.trans h1)
    split
    · have hle1 : Real.exp (-((m : ℝ) / U)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg _) U_pos.le))
      nlinarith [U_pos]
    · exact (le_div_iff₀ U_pos).1 hres_ge

private theorem nhas_expNeg {b : NBox} {x : ℝ} (hx : NHas b x) :
    NHas b.expNeg (Real.exp (-x)) := by
  have hlo : (b.lo : ℝ) / U ≤ x := (div_le_iff₀ U_pos).2 hx.1
  have hhi : x ≤ (b.hi : ℝ) / U := (le_div_iff₀ U_pos).2 hx.2
  exact ⟨(exp_neg_nat_lo_le b.hi).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) U_pos.le),
         (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) U_pos.le).trans (le_exp_neg_nat_hi b.lo)⟩

end IntervalSoundness

/-! ## Section 2: Certificate parameters, piecewise-linear majorant, and exact radial moment -/

/-- Scale parameter `α = 3242 / 4096 = 1621 / 2048`. -/
def m1Alpha : ℝ := 3242 / 4096

/-- Three integer Gaussian widths `[3, 7, 13]`. -/
def m1Widths : Fin 3 → ℝ := ![3, 7, 13]

/-- Rank-2 dyadic Gram factor `C` (exact denominator `128`). -/
def m1GramC : Fin 2 → Fin 3 → ℝ :=
  ![![-44 / 128, 84 / 128, 435 / 128],
    ![-45 / 128, 188 / 128, -41 / 128]]

private def m1HingesZ : List (ℕ × ℤ) :=
  [(1, 2128), (2, -8448), (4, -3096), (6, -13604),
   (10, -176), (14, 5252), (20, 2702), (28, 528),
   (36, -2), (48, 7), (64, 21), (80, -1), (96, 1)]

/-- Piecewise-linear radial profile `h(u) = u * g(u)`, expressed as a signed hinge sum. -/
def m1Profile (u : ℝ) : ℝ :=
  (m1HingesZ.map fun kw => ((kw.2 : ℝ) / 1024) * max 0 ((kw.1 : ℝ) / 64 - u)).sum

/-- Radial majorant `g(u) = h(u) / u`. -/
def m1Majorant (u : ℝ) : ℝ := m1Profile u / u

private theorem m1Alpha_eq : (M1Interval.certAlpha : ℝ) / U = m1Alpha := by
  norm_num [M1Interval.certAlpha, U, M1Interval.unit, m1Alpha]

private theorem m1Widths_pos : ∀ i : Fin 3, 0 < m1Widths i := by
  intro i; fin_cases i <;> norm_num [m1Widths]

private def termWeight (tm : M1Interval.Term) : ℝ :=
  if tm.gPos then (tm.gAbs : ℝ) / U else -((tm.gAbs : ℝ) / U)

private theorem gaussMellinGram_eq_terms (θ u : ℝ) :
    gaussMellinGram m1Widths m1GramC 1 θ u =
      (M1Interval.certTerms.map fun tm =>
        termWeight tm * gaussMellinKernel (tm.p : ℝ) (tm.q : ℝ) 1 θ u).sum := by
  change ∑ l : Fin 2, ∑ i : Fin 3, ∑ j : Fin 3,
      m1GramC l i * m1GramC l j * gaussMellinKernel (m1Widths i) (m1Widths j) 1 θ u = _
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, m1Widths, m1GramC,
    M1Interval.certTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    termWeight, U, M1Interval.unit, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ite_true]
  norm_num
  ring

private def segInterp (x0 x1 y0 y1 : ℕ) (u : ℝ) : ℝ :=
  ((y0 : ℝ) / U * ((x1 : ℝ) / U - u) + (y1 : ℝ) / U * (u - (x0 : ℝ) / U)) /
    ((x1 : ℝ) / U - (x0 : ℝ) / U)

private theorem segInterp_left {x0 x1 y0 y1 : ℕ} (hlt : x0 < x1) :
    segInterp x0 x1 y0 y1 ((x0 : ℝ) / U) = (y0 : ℝ) / U := by
  unfold segInterp
  have hne : (x1 : ℝ) / U - (x0 : ℝ) / U ≠ 0 :=
    (sub_pos.mpr (div_lt_div_of_pos_right (by exact_mod_cast hlt) U_pos)).ne'
  rw [sub_self, mul_zero, add_zero, mul_div_cancel_right₀ _ hne]

private theorem segInterp_right {x0 x1 y0 y1 : ℕ} (hlt : x0 < x1) :
    segInterp x0 x1 y0 y1 ((x1 : ℝ) / U) = (y1 : ℝ) / U := by
  unfold segInterp
  have hne : (x1 : ℝ) / U - (x0 : ℝ) / U ≠ 0 :=
    (sub_pos.mpr (div_lt_div_of_pos_right (by exact_mod_cast hlt) U_pos)).ne'
  rw [sub_self, mul_zero, zero_add, mul_div_cancel_right₀ _ hne]

private def hingeC0 (b64 : ℕ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (k, w) :: rest => (if Nat.ble b64 k then w * (k : ℤ) else 0) + hingeC0 b64 rest

private def hingeS1 (b64 : ℕ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (k, w) :: rest => (if Nat.ble b64 k then w else 0) + hingeS1 b64 rest

private def hingeMomNum : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (k, w) :: rest => w * ((k : ℤ) ^ 3) + hingeMomNum rest

private theorem hinge_sum_affine (l : List (ℕ × ℤ)) (a64 b64 : ℕ) (u : ℝ)
    (hu1 : (a64 : ℝ) / 64 ≤ u) (hu2 : u ≤ (b64 : ℝ) / 64)
    (hsplit : l.all (fun kw => Nat.ble kw.1 a64 || Nat.ble b64 kw.1) = true) :
    (l.map fun kw => ((kw.2 : ℝ) / 1024) * max 0 ((kw.1 : ℝ) / 64 - u)).sum =
      ((hingeC0 b64 l : ℤ) : ℝ) / 65536 - ((hingeS1 b64 l : ℤ) : ℝ) / 1024 * u := by
  induction l with
  | nil => simp [hingeC0, hingeS1]
  | cons kw rest ih =>
    rcases kw with ⟨k, w⟩
    simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true] at hsplit
    have ih' := ih hsplit.2
    simp only [List.map_cons, List.sum_cons, hingeC0, hingeS1, Int.cast_add]
    rw [ih']
    cases hbk : Nat.ble b64 k
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_add]
      have hka : k ≤ a64 := Nat.le_of_ble_eq_true (hsplit.1.resolve_right (by simp [hbk]))
      have hkar : (k : ℝ) / 64 ≤ (a64 : ℝ) / 64 := div_le_div_of_nonneg_right (by exact_mod_cast hka) (by norm_num)
      rw [max_eq_left (by linarith), mul_zero, zero_add]
    · simp only [↓reduceIte, Int.cast_mul, Int.cast_natCast]
      have hbk' : b64 ≤ k := Nat.le_of_ble_eq_true hbk
      have hbkr : (b64 : ℝ) / 64 ≤ (k : ℝ) / 64 := div_le_div_of_nonneg_right (by exact_mod_cast hbk') (by norm_num)
      rw [max_eq_right (by linarith)]
      ring

private theorem hinge_sum_zero (l : List (ℕ × ℤ)) (a64 : ℕ) (u : ℝ)
    (hu : (a64 : ℝ) / 64 ≤ u) (hle : l.all (fun kw => Nat.ble kw.1 a64) = true) :
    (l.map fun kw => ((kw.2 : ℝ) / 1024) * max 0 ((kw.1 : ℝ) / 64 - u)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons kw rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hle
    have hka : kw.1 ≤ a64 := Nat.le_of_ble_eq_true hle.1
    have hkar : (kw.1 : ℝ) / 64 ≤ (a64 : ℝ) / 64 := div_le_div_of_nonneg_right (by exact_mod_cast hka) (by norm_num)
    simp only [List.map_cons, List.sum_cons]
    rw [max_eq_left (by linarith), mul_zero, zero_add, ih hle.2]

private def segCheckOK (s : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let a64 := s.1 / 17179869184
  let b64 := s.2.1 / 17179869184
  (s.1 == a64 * 17179869184) && (s.2.1 == b64 * 17179869184) && Nat.ble (a64 + 1) b64 &&
  (m1HingesZ.all fun kw => Nat.ble kw.1 a64 || Nat.ble b64 kw.1) &&
  (hingeC0 b64 m1HingesZ * ((s.2.1 - s.1 : ℕ) : ℤ) * 16777216 ==
    (s.2.2.1 : ℤ) * (s.2.1 : ℤ) - (s.2.2.2 : ℤ) * (s.1 : ℤ)) &&
  (-hingeS1 b64 m1HingesZ * ((s.2.1 - s.1 : ℕ) : ℤ) ==
    ((s.2.2.2 : ℤ) - (s.2.2.1 : ℤ)) * 1024)

private theorem certSegments_check_ok : M1Interval.certSegments.all segCheckOK = true := by decide

private theorem m1Profile_eq_seg :
    ∀ s ∈ M1Interval.certSegments, ∀ u : ℝ,
      (s.1 : ℝ) / U ≤ u → u ≤ (s.2.1 : ℝ) / U →
      m1Profile u = segInterp s.1 s.2.1 s.2.2.1 s.2.2.2 u := by
  intro s hs u h1 h2
  have hok := List.all_eq_true.mp certSegments_check_ok s hs
  unfold segCheckOK at hok
  dsimp only at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hs1, hs2⟩, hab⟩, hsplit⟩, hc0_eq⟩, hs1_eq⟩ := hok
  set a64 := s.1 / 17179869184
  set b64 := s.2.1 / 17179869184
  have h1eq : s.1 = a64 * 17179869184 := beq_iff_eq.mp hs1
  have h2eq : s.2.1 = b64 * 17179869184 := beq_iff_eq.mp hs2
  have hlt_ab : a64 < b64 := Nat.le_of_ble_eq_true hab
  have hlt_s : s.1 < s.2.1 := by rw [h1eq, h2eq]; exact Nat.mul_lt_mul_of_pos_right hlt_ab (by decide)
  have hstep : (17179869184 : ℝ) / U = 1 / 64 := by norm_num [U, M1Interval.unit]
  have hu1 : (a64 : ℝ) / 64 ≤ u := by
    have : (s.1 : ℝ) / U = (a64 : ℝ) / 64 := by
      rw [h1eq]; push_cast; rw [mul_div_assoc, hstep]; ring
    linarith
  have hu2 : u ≤ (b64 : ℝ) / 64 := by
    have : (s.2.1 : ℝ) / U = (b64 : ℝ) / 64 := by
      rw [h2eq]; push_cast; rw [mul_div_assoc, hstep]; ring
    linarith
  unfold m1Profile segInterp
  rw [hinge_sum_affine m1HingesZ a64 b64 u hu1 hu2 hsplit]
  have hc0_r : ((hingeC0 b64 m1HingesZ : ℤ) : ℝ) * ((s.2.1 : ℝ) - (s.1 : ℝ)) * 16777216 =
      (s.2.2.1 : ℝ) * (s.2.1 : ℝ) - (s.2.2.2 : ℝ) * (s.1 : ℝ) := by
    have hZ := beq_iff_eq.mp hc0_eq
    have hR : (((hingeC0 b64 m1HingesZ * ((s.2.1 - s.1 : ℕ) : ℤ) * 16777216 : ℤ)) : ℝ) =
        (((s.2.2.1 : ℤ) * (s.2.1 : ℤ) - (s.2.2.2 : ℤ) * (s.1 : ℤ) : ℤ) : ℝ) := by exact_mod_cast hZ
    push_cast at hR
    rw [Nat.cast_sub hlt_s.le] at hR
    exact hR
  have hs1_r : -((hingeS1 b64 m1HingesZ : ℤ) : ℝ) * ((s.2.1 : ℝ) - (s.1 : ℝ)) =
      ((s.2.2.2 : ℝ) - (s.2.2.1 : ℝ)) * 1024 := by
    have hZ := beq_iff_eq.mp hs1_eq
    have hR : (((-hingeS1 b64 m1HingesZ * ((s.2.1 - s.1 : ℕ) : ℤ) : ℤ)) : ℝ) =
        ((((s.2.2.2 : ℤ) - (s.2.2.1 : ℤ)) * 1024 : ℤ) : ℝ) := by exact_mod_cast hZ
    push_cast at hR
    rw [Nat.cast_sub hlt_s.le] at hR
    exact hR
  have hdx_ne : (s.2.1 : ℝ) - (s.1 : ℝ) ≠ 0 := (sub_pos.mpr (by exact_mod_cast hlt_s)).ne'
  have hdxU_ne : (s.2.1 : ℝ) / U - (s.1 : ℝ) / U ≠ 0 := by
    rw [← sub_div]; exact div_ne_zero hdx_ne U_pos.ne'
  have hU65536 : U = 65536 * 16777216 := by norm_num [U, M1Interval.unit]
  have hRHS : ((s.2.2.1 : ℝ) / U * ((s.2.1 : ℝ) / U - u) + (s.2.2.2 : ℝ) / U * (u - (s.1 : ℝ) / U)) /
      ((s.2.1 : ℝ) / U - (s.1 : ℝ) / U) =
      ((s.2.2.1 : ℝ) * (s.2.1 : ℝ) - (s.2.2.2 : ℝ) * (s.1 : ℝ)) / (U * ((s.2.1 : ℝ) - (s.1 : ℝ))) +
      (((s.2.2.2 : ℝ) - (s.2.2.1 : ℝ)) / ((s.2.1 : ℝ) - (s.1 : ℝ))) * u := by
    field_simp [U_pos.ne', hdx_ne, hdxU_ne]; ring
  rw [hRHS, ← hc0_r, hU65536]
  have h1' : ((hingeC0 b64 m1HingesZ : ℤ) : ℝ) / 65536 =
      ((hingeC0 b64 m1HingesZ : ℤ) : ℝ) * ((s.2.1 : ℝ) - (s.1 : ℝ)) * 16777216 /
        (65536 * 16777216 * ((s.2.1 : ℝ) - (s.1 : ℝ))) := by
    field_simp [hdx_ne]
  have h2' : -(((hingeS1 b64 m1HingesZ : ℤ) : ℝ) / 1024) =
      ((s.2.2.2 : ℝ) - (s.2.2.1 : ℝ)) / ((s.2.1 : ℝ) - (s.1 : ℝ)) := by
    rw [eq_div_iff hdx_ne]
    linarith [hs1_r]
  rw [h1', ← h2']; ring

private theorem m1Profile_eq_zero_of_ge {u : ℝ} (hu : (1649267441664 : ℝ) / U ≤ u) :
    m1Profile u = 0 := by
  unfold m1Profile
  have h96 : (96 : ℝ) / 64 ≤ u := by
    have : (1649267441664 : ℝ) / U = (96 : ℝ) / 64 := by norm_num [U, M1Interval.unit]
    linarith
  exact hinge_sum_zero m1HingesZ 96 u h96 (by decide)

private def segsChain (lo hi : ℕ) : List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => false
  | [(x0, x1, _, _)] => (lo == x0) && (x1 == hi)
  | (x0, x1, _, _) :: rest => (lo == x0) && segsChain x1 hi rest

private theorem exists_seg_of_chain {lo hi : ℕ} {l : List (ℕ × ℕ × ℕ × ℕ)}
    (hc : segsChain lo hi l = true) {u : ℝ} (h1 : (lo : ℝ) / U ≤ u) (h2 : u ≤ (hi : ℝ) / U) :
    ∃ s ∈ l, (s.1 : ℝ) / U ≤ u ∧ u ≤ (s.2.1 : ℝ) / U := by
  induction l generalizing lo with
  | nil => cases hc
  | cons s rest ih =>
    rcases s with ⟨x0, x1, y0, y1⟩
    cases rest with
    | nil =>
      simp only [segsChain, Bool.and_eq_true] at hc
      have hx0 : lo = x0 := beq_iff_eq.mp hc.1
      have hx1 : x1 = hi := beq_iff_eq.mp hc.2
      subst hx0; subst hx1
      exact ⟨(lo, x1, y0, y1), by simp, h1, h2⟩
    | cons s2 rest2 =>
      simp only [segsChain, Bool.and_eq_true] at hc
      have hx0 : lo = x0 := beq_iff_eq.mp hc.1
      subst hx0
      rcases le_total u ((x1 : ℝ) / U) with hle | hge
      · exact ⟨(lo, x1, y0, y1), by simp, h1, hle⟩
      · obtain ⟨t, ht, ht1, ht2⟩ := ih hc.2 hge
        exact ⟨t, by simp [ht], ht1, ht2⟩

private theorem mem_certSegments_of_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ (1649267441664 : ℝ) / U) :
    ∃ s ∈ M1Interval.certSegments, (s.1 : ℝ) / U ≤ u ∧ u ≤ (s.2.1 : ℝ) / U :=
  exists_seg_of_chain (by decide : segsChain 0 1649267441664 M1Interval.certSegments = true)
    (by simp [hu0]) hu1

private theorem segInterp_nonneg {x0 x1 y0 y1 : ℕ} {u : ℝ}
    (hx : (x0 : ℝ) / U < (x1 : ℝ) / U) (h1 : (x0 : ℝ) / U ≤ u) (h2 : u ≤ (x1 : ℝ) / U) :
    0 ≤ segInterp x0 x1 y0 y1 u := by
  unfold segInterp
  apply div_nonneg _ (sub_pos.mpr hx).le
  exact add_nonneg
    (mul_nonneg (div_nonneg (Nat.cast_nonneg _) U_pos.le) (sub_nonneg.mpr h2))
    (mul_nonneg (div_nonneg (Nat.cast_nonneg _) U_pos.le) (sub_nonneg.mpr h1))

private theorem m1Profile_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ m1Profile u := by
  rcases le_total u ((1649267441664 : ℝ) / U) with hle | hge
  · obtain ⟨s, hs, h1, h2⟩ := mem_certSegments_of_Icc hu hle
    rw [m1Profile_eq_seg s hs u h1 h2]
    have hlt : s.1 < s.2.1 := by
      have : ∀ t ∈ M1Interval.certSegments, t.1 < t.2.1 := by decide
      exact this s hs
    exact segInterp_nonneg (div_lt_div_of_pos_right (by exact_mod_cast hlt) U_pos) h1 h2
  · rw [m1Profile_eq_zero_of_ge hge]

theorem m1Majorant_nonneg : ∀ u ≥ 0, 0 ≤ m1Majorant u :=
  fun _ hu => div_nonneg (m1Profile_nonneg hu) hu

private theorem hinge_moment_unit {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun r : ℝ => r * max 0 (t - r)) (Set.Ioi 0) ∧
      ∫ r in Set.Ioi (0:ℝ), r * max 0 (t - r) = t ^ 3 / 6 := by
  let S := Set.Ioc (0:ℝ) t
  let P (r : ℝ) := t * r - r ^ 2
  have hs : MeasurableSet S := measurableSet_Ioc
  have he : Set.EqOn (fun r => r * max 0 (t - r)) (S.indicator P) (Set.Ioi 0) := by
    intro r hr
    dsimp only
    by_cases h : r ≤ t
    · rw [Set.indicator_of_mem (show r ∈ S from ⟨hr, h⟩), max_eq_right (by linarith)]
      dsimp [P]; ring
    · rw [Set.indicator_of_notMem (show r ∉ S from fun z => h z.2),
          max_eq_left (by linarith), mul_zero]
  have hi : IntegrableOn P S :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
      ((show Continuous P by dsimp [P]; fun_prop).intervalIntegrable ..)
  refine ⟨(hi.integrable_indicator hs).integrableOn.congr_fun he.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_indicator hs, Measure.restrict_restrict hs,
      Set.inter_eq_left.mpr (show S ⊆ Set.Ioi 0 from fun _ h => h.1)]
  change ∫ r in Set.Ioc (0:ℝ) t, P r = _
  rw [← intervalIntegral.integral_of_le ht]
  dsimp [P]
  have ht1 : IntervalIntegrable (fun r : ℝ => t * r) volume 0 t :=
    (show Continuous (fun r : ℝ => t * r) by fun_prop).intervalIntegrable ..
  have ht2 : IntervalIntegrable (fun r : ℝ => r ^ 2) volume 0 t :=
    (show Continuous (fun r : ℝ => r ^ 2) by fun_prop).intervalIntegrable ..
  rw [intervalIntegral.integral_sub ht1 ht2, intervalIntegral.integral_const_mul,
      integral_pow, integral_id]
  norm_num; ring

theorem m1Majorant_moment :
    IntegrableOn (fun r : ℝ => r ^ 2 * m1Majorant r) (Set.Ioi 0) ∧
    ∫ r in Set.Ioi (0:ℝ), r ^ 2 * m1Majorant r = 3174917 / 100663296 := by
  have hlist : ∀ l : List (ℕ × ℤ),
      IntegrableOn (fun r : ℝ => (l.map fun kw => ((kw.2 : ℝ) / 1024) * (r * max 0 ((kw.1 : ℝ) / 64 - r))).sum) (Set.Ioi 0) ∧
      ∫ r in Set.Ioi (0:ℝ), (l.map fun kw => ((kw.2 : ℝ) / 1024) * (r * max 0 ((kw.1 : ℝ) / 64 - r))).sum =
        ((hingeMomNum l : ℤ) : ℝ) / 1610612736 := by
    intro l
    induction l with
    | nil => simp [hingeMomNum]
    | cons kw rest ih =>
      rcases kw with ⟨k, w⟩
      have h1 := hinge_moment_unit (t := (k : ℝ) / 64) (div_nonneg (Nat.cast_nonneg _) (by norm_num))
      simp only [List.map_cons, List.sum_cons, hingeMomNum, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      refine ⟨(h1.1.const_mul ((w : ℝ) / 1024)).add ih.1, ?_⟩
      rw [integral_add (h1.1.const_mul ((w : ℝ) / 1024)) ih.1, integral_const_mul, h1.2, ih.2]
      ring
  have hm := hlist m1HingesZ
  have he (r : ℝ) : r ^ 2 * m1Majorant r =
      (m1HingesZ.map fun kw => ((kw.2 : ℝ) / 1024) * (r * max 0 ((kw.1 : ℝ) / 64 - r))).sum := by
    by_cases h : r = 0
    · simp [h, m1Majorant, m1HingesZ]
    rw [m1Majorant, show r ^ 2 * (m1Profile r / r) = r * m1Profile r by field_simp]
    unfold m1Profile
    rw [list_mul_sum, List.map_map]
    congr 1; apply List.map_congr_left; intro kw _; dsimp [Function.comp]; ring
  simp_rw [he]
  refine ⟨hm.1, hm.2.trans ?_⟩
  have hmom : hingeMomNum m1HingesZ = 50798672 := by decide
  rw [hmom]
  norm_num

/-- Verified upper bound on the all-density exchange constant: `C ≤ 1.188 < 1.19 < 1.20`. -/
theorem m1_certified_constant_le_1188 :
    m1Alpha + 4 * Real.pi * ∫ u in Set.Ioi (0:ℝ), u ^ 2 * m1Majorant u ≤ 1188 / 1000 := by
  rw [m1Majorant_moment.2]
  norm_num [m1Alpha]
  linarith [Real.pi_lt_d20]

/-! ## Section 3: Soundness of `hLoAt` and `lowerLine` -/

private theorem hLoAtSegs_le (l : List (ℕ × ℕ × ℕ × ℕ))
    (hl : ∀ s ∈ l, s ∈ M1Interval.certSegments ∧ s.1 < s.2.1) (x : ℕ) :
    (M1Interval.hLoAtSegs l x : ℝ) / U ≤ m1Profile ((x : ℝ) / U) := by
  induction l with
  | nil =>
    simp [M1Interval.hLoAtSegs]
    exact m1Profile_nonneg (div_nonneg (Nat.cast_nonneg _) U_pos.le)
  | cons s rest ih =>
    rcases s with ⟨x0, x1, y0, y1⟩
    have hmem := hl (x0, x1, y0, y1) (by simp)
    unfold M1Interval.hLoAtSegs
    split
    · rename_i hcond
      simp only [Bool.and_eq_true] at hcond
      have h1 : x0 ≤ x := Nat.le_of_ble_eq_true hcond.1
      have h2 : x ≤ x1 := Nat.le_of_ble_eq_true hcond.2
      have h1r : (x0 : ℝ) / U ≤ (x : ℝ) / U := div_le_div_of_nonneg_right (by exact_mod_cast h1) U_pos.le
      have h2r : (x : ℝ) / U ≤ (x1 : ℝ) / U := div_le_div_of_nonneg_right (by exact_mod_cast h2) U_pos.le
      rw [m1Profile_eq_seg _ hmem.1 _ h1r h2r]
      unfold segInterp
      have hf := nat_div_floor (y0 * (x1 - x) + y1 * (x - x0)) (x1 - x0)
      have hcast1 : ((x1 - x : ℕ) : ℝ) = (x1 : ℝ) - (x : ℝ) := Nat.cast_sub h2
      have hcast2 : ((x - x0 : ℕ) : ℝ) = (x : ℝ) - (x0 : ℝ) := Nat.cast_sub h1
      have hcast3 : ((x1 - x0 : ℕ) : ℝ) = (x1 : ℝ) - (x0 : ℝ) := Nat.cast_sub hmem.2.le
      push_cast at hf
      rw [hcast1, hcast2, hcast3] at hf
      have hdpos : (0 : ℝ) < (x1 : ℝ) / U - (x0 : ℝ) / U :=
        sub_pos.mpr (div_lt_div_of_pos_right (by exact_mod_cast hmem.2) U_pos)
      rw [div_le_div_iff₀ U_pos hdpos]
      have hL : (((y0 * (x1 - x) + y1 * (x - x0)) / (x1 - x0) : ℕ) : ℝ) * ((x1 : ℝ) / U - (x0 : ℝ) / U) =
          ((((y0 * (x1 - x) + y1 * (x - x0)) / (x1 - x0) : ℕ) : ℝ) * ((x1 : ℝ) - (x0 : ℝ))) / U := by ring
      have hR : ((y0 : ℝ) / U * ((x1 : ℝ) / U - (x : ℝ) / U) + (y1 : ℝ) / U * ((x : ℝ) / U - (x0 : ℝ) / U)) * U =
          ((y0 : ℝ) * ((x1 : ℝ) - (x : ℝ)) + (y1 : ℝ) * ((x : ℝ) - (x0 : ℝ))) / U := by
        field_simp [U_pos.ne']
      rw [hL, hR]
      exact div_le_div_of_nonneg_right hf U_pos.le
    · exact ih (fun t ht => hl t (by simp [ht]))

private theorem hLoAt_le (x : ℕ) :
    (M1Interval.hLoAt x : ℝ) / U ≤ m1Profile ((x : ℝ) / U) := by
  apply hLoAtSegs_le M1Interval.certSegments
  intro s hs
  refine ⟨hs, ?_⟩
  have hlt : ∀ t ∈ M1Interval.certSegments, t.1 < t.2.1 := by decide
  exact hlt s hs

private theorem interceptAt_le (mP mN x : ℕ) :
    let p := M1Interval.interceptAt mP mN x
    ((p.1 : ℝ) - (p.2 : ℝ)) / U + (((mP : ℝ) - (mN : ℝ)) / U) * ((x : ℝ) / U) ≤
      m1Profile ((x : ℝ) / U) := by
  dsimp only [M1Interval.interceptAt]
  rw [nat_sub_pair_eq]
  have hh := hLoAt_le x
  have hf' := nat_mul_div_unit_floor mN x
  have hc' := nat_mul_div_unit_ceil mP x
  push_cast
  have hsplit : (((M1Interval.hLoAt x : ℝ) + ((mN * x / M1Interval.unit : ℕ) : ℝ)) -
      (((mP * x + M1Interval.unitM1) / M1Interval.unit : ℕ) : ℝ)) / U =
      (M1Interval.hLoAt x : ℝ) / U + ((mN * x / M1Interval.unit : ℕ) : ℝ) / U -
      (((mP * x + M1Interval.unitM1) / M1Interval.unit : ℕ) : ℝ) / U := by ring
  rw [hsplit]
  have hm_split : (((mP : ℝ) - (mN : ℝ)) / U) * ((x : ℝ) / U) =
      ((mP : ℝ) / U) * ((x : ℝ) / U) - ((mN : ℝ) / U) * ((x : ℝ) / U) := by ring
  linarith [hh, hf', hc', hm_split]

private theorem minPair_le_left (a b : ℕ × ℕ) :
    ((M1Interval.minPair a b).1 : ℝ) - ((M1Interval.minPair a b).2 : ℝ) ≤ (a.1 : ℝ) - (a.2 : ℝ) := by
  unfold M1Interval.minPair
  split
  · exact le_rfl
  · rename_i h
    have hlt : b.1 + a.2 < a.1 + b.2 := Nat.lt_of_not_le fun hc => h (Nat.ble_eq_true_of_le hc)
    have hr : (b.1 : ℝ) + (a.2 : ℝ) ≤ (a.1 : ℝ) + (b.2 : ℝ) := by exact_mod_cast hlt.le
    linarith

private theorem minPair_le_right (a b : ℕ × ℕ) :
    ((M1Interval.minPair a b).1 : ℝ) - ((M1Interval.minPair a b).2 : ℝ) ≤ (b.1 : ℝ) - (b.2 : ℝ) := by
  unfold M1Interval.minPair
  split
  · rename_i h
    have hle : a.1 + b.2 ≤ b.1 + a.2 := Nat.le_of_ble_eq_true h
    have hr : (a.1 : ℝ) + (b.2 : ℝ) ≤ (b.1 : ℝ) + (a.2 : ℝ) := by exact_mod_cast hle
    linarith
  · exact le_rfl

private theorem minIntercept_le (mP mN : ℕ) (l : List ℕ) (acc : ℕ × ℕ) :
    let res := M1Interval.minIntercept mP mN l acc
    ((res.1 : ℝ) - (res.2 : ℝ) ≤ (acc.1 : ℝ) - (acc.2 : ℝ)) ∧
    (∀ x ∈ l, (res.1 : ℝ) - (res.2 : ℝ) ≤
      ((M1Interval.interceptAt mP mN x).1 : ℝ) - ((M1Interval.interceptAt mP mN x).2 : ℝ)) := by
  unfold M1Interval.minIntercept
  induction l generalizing acc with
  | nil =>
    simp only [List.foldl_nil]
    exact ⟨le_rfl, fun _ h => by cases h⟩
  | cons x rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨hacc, hall⟩ := ih (M1Interval.minPair acc (M1Interval.interceptAt mP mN x))
    refine ⟨hacc.trans (minPair_le_left _ _), ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hacc.trans (minPair_le_right _ _)
    · exact hall y hy'

private theorem affine_le_of_endpoints {a b c d x l r : ℝ}
    (hl : a + b * l ≤ c + d * l) (hr : a + b * r ≤ c + d * r)
    (h1 : l ≤ x) (h2 : x ≤ r) : a + b * x ≤ c + d * x := by
  rcases le_total b d with hbd | hdb
  · nlinarith [mul_nonneg (sub_nonneg.mpr hbd) (sub_nonneg.mpr h1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hdb) (sub_nonneg.mpr h2)]

private theorem lowerLine_of_intercept {lo hi aP aN mP mN : ℕ} {u : ℝ}
    (hlo : (lo : ℝ) / U ≤ u) (hhi : u ≤ (hi : ℝ) / U)
    (hpt : ∀ x : ℕ, (x = lo ∨ x = hi ∨ (x ∈ M1Interval.certKnots ∧ lo < x ∧ x < hi)) →
      ((aP : ℝ) - (aN : ℝ)) / U + (((mP : ℝ) - (mN : ℝ)) / U) * ((x : ℝ) / U) ≤
        m1Profile ((x : ℝ) / U)) :
    ((aP : ℝ) - (aN : ℝ)) / U + (((mP : ℝ) - (mN : ℝ)) / U) * u ≤ m1Profile u := by
  set a : ℝ := ((aP : ℝ) - (aN : ℝ)) / U
  set m : ℝ := ((mP : ℝ) - (mN : ℝ)) / U
  have hpt_knot : ∀ x : ℕ, x ∈ M1Interval.certKnots → lo ≤ x → x ≤ hi →
      a + m * ((x : ℝ) / U) ≤ m1Profile ((x : ℝ) / U) := by
    intro x hx h1 h2
    rcases h1.eq_or_lt with rfl | h1'
    · exact hpt _ (Or.inl rfl)
    rcases h2.eq_or_lt with rfl | h2'
    · exact hpt _ (Or.inr (Or.inl rfl))
    exact hpt _ (Or.inr (Or.inr ⟨hx, h1', h2'⟩))
  -- Helper: on any segment (x0, x1, y0, y1) ∈ certSegments containing u, clip [lo, hi] to [max lo x0, min hi x1]
  have hseg : ∀ s ∈ M1Interval.certSegments,
      (s.1 : ℝ) / U ≤ u → u ≤ (s.2.1 : ℝ) / U → a + m * u ≤ m1Profile u := by
    intro s hs hu1 hu2
    have hknots : s.1 ∈ M1Interval.certKnots ∧ s.2.1 ∈ M1Interval.certKnots ∧ s.1 < s.2.1 := by
      have hall : ∀ t ∈ M1Interval.certSegments,
          t.1 ∈ M1Interval.certKnots ∧ t.2.1 ∈ M1Interval.certKnots ∧ t.1 < t.2.1 := by decide
      exact hall s hs
    set lN := max lo s.1
    set rN := min hi s.2.1
    have hl_le_u : (lN : ℝ) / U ≤ u := by
      dsimp [lN]; rcases le_total lo s.1 with h | h
      · rw [max_eq_right h]; exact hu1
      · rw [max_eq_left h]; exact hlo
    have hu_le_r : u ≤ (rN : ℝ) / U := by
      dsimp [rN]; rcases le_total hi s.2.1 with h | h
      · rw [min_eq_left h]; exact hhi
      · rw [min_eq_right h]; exact hu2
    have hl_in_seg : (s.1 : ℝ) / U ≤ (lN : ℝ) / U ∧ (lN : ℝ) / U ≤ (s.2.1 : ℝ) / U :=
      ⟨div_le_div_of_nonneg_right (by exact_mod_cast le_max_right lo s.1) U_pos.le, hl_le_u.trans hu2⟩
    have hr_in_seg : (s.1 : ℝ) / U ≤ (rN : ℝ) / U ∧ (rN : ℝ) / U ≤ (s.2.1 : ℝ) / U :=
      ⟨hu1.trans hu_le_r, div_le_div_of_nonneg_right (by exact_mod_cast min_le_right hi s.2.1) U_pos.le⟩
    have hl_ok : a + m * ((lN : ℝ) / U) ≤ m1Profile ((lN : ℝ) / U) := by
      rcases le_total lo s.1 with h | h
      · rw [show lN = s.1 from max_eq_right h]
        have hs1_le_hi : s.1 ≤ hi := by
          have : (s.1 : ℝ) / U ≤ (hi : ℝ) / U := hu1.trans hhi
          exact_mod_cast (div_le_div_iff_of_pos_right U_pos).1 this
        exact hpt_knot s.1 hknots.1 h hs1_le_hi
      · rw [show lN = lo from max_eq_left h]
        exact hpt lo (Or.inl rfl)
    have hr_ok : a + m * ((rN : ℝ) / U) ≤ m1Profile ((rN : ℝ) / U) := by
      rcases le_total hi s.2.1 with h | h
      · rw [show rN = hi from min_eq_left h]
        exact hpt hi (Or.inr (Or.inl rfl))
      · rw [show rN = s.2.1 from min_eq_right h]
        have hlo_le_s2 : lo ≤ s.2.1 := by
          have : (lo : ℝ) / U ≤ (s.2.1 : ℝ) / U := hlo.trans hu2
          exact_mod_cast (div_le_div_iff_of_pos_right U_pos).1 this
        exact hpt_knot s.2.1 hknots.2.1 hlo_le_s2 h
    rw [m1Profile_eq_seg s hs u hu1 hu2]
    rw [m1Profile_eq_seg s hs _ hl_in_seg.1 hl_in_seg.2] at hl_ok
    rw [m1Profile_eq_seg s hs _ hr_in_seg.1 hr_in_seg.2] at hr_ok
    set dx := (s.2.1 : ℝ) / U - (s.1 : ℝ) / U
    have hdx_ne : dx ≠ 0 := (sub_pos.mpr (div_lt_div_of_pos_right (by exact_mod_cast hknots.2.2) U_pos)).ne'
    have haff (z : ℝ) : segInterp s.1 s.2.1 s.2.2.1 s.2.2.2 z =
        (((s.2.2.1 : ℝ) / U * ((s.2.1 : ℝ) / U) - (s.2.2.2 : ℝ) / U * ((s.1 : ℝ) / U)) / dx) +
        (((s.2.2.2 : ℝ) / U - (s.2.2.1 : ℝ) / U) / dx) * z := by
      unfold segInterp; dsimp [dx]; field_simp [hdx_ne, U_pos.ne']; ring
    rw [haff] at hl_ok hr_ok ⊢
    exact affine_le_of_endpoints hl_ok hr_ok hl_le_u hu_le_r
  rcases le_total u ((1649267441664 : ℝ) / U) with hle_end | hge
  · obtain ⟨s, hs, hu1, hu2⟩ := mem_certSegments_of_Icc
      (le_trans (div_nonneg (Nat.cast_nonneg _) U_pos.le) hlo) hle_end
    exact hseg s hs hu1 hu2
  -- Tail u >= 1649267441664 / U: m1Profile is identically 0
  rw [m1Profile_eq_zero_of_ge hge]
  set lN := max lo 1649267441664
  have hl_le_u : (lN : ℝ) / U ≤ u := by
    dsimp [lN]; rcases le_total lo 1649267441664 with h | h
    · rw [max_eq_right h]; exact hge
    · rw [max_eq_left h]; exact hlo
  have hl_ok : a + m * ((lN : ℝ) / U) ≤ 0 := by
    rcases le_total lo 1649267441664 with h | h
    · rw [show lN = 1649267441664 from max_eq_right h]
      have h16_le_hi : 1649267441664 ≤ hi := by
        have : (1649267441664 : ℝ) / U ≤ (hi : ℝ) / U := hge.trans hhi
        exact_mod_cast (div_le_div_iff_of_pos_right U_pos).1 this
      have hk_mem : 1649267441664 ∈ M1Interval.certKnots := by decide
      simpa [m1Profile_eq_zero_of_ge le_rfl] using hpt_knot 1649267441664 hk_mem h h16_le_hi
    · rw [show lN = lo from max_eq_left h]
      have hlo_ge : (1649267441664 : ℝ) / U ≤ (lo : ℝ) / U :=
        div_le_div_of_nonneg_right (by exact_mod_cast h) U_pos.le
      simpa [m1Profile_eq_zero_of_ge hlo_ge] using hpt lo (Or.inl rfl)
  have hr_ok : a + m * ((hi : ℝ) / U) ≤ 0 := by
    have hhi_ge : (1649267441664 : ℝ) / U ≤ (hi : ℝ) / U := hge.trans hhi
    simpa [m1Profile_eq_zero_of_ge hhi_ge] using hpt hi (Or.inr (Or.inl rfl))
  simpa using affine_le_of_endpoints (c := 0) (d := 0) (by simpa using hl_ok) (by simpa using hr_ok) hl_le_u hhi

private theorem minIntercept_minPair_le (mP mN : ℕ) (l : List ℕ) (a b : ℕ × ℕ) :
    (((M1Interval.minIntercept mP mN l (M1Interval.minPair a b)).1 : ℝ) -
      ((M1Interval.minIntercept mP mN l (M1Interval.minPair a b)).2 : ℝ) ≤ (a.1 : ℝ) - (a.2 : ℝ)) ∧
    (((M1Interval.minIntercept mP mN l (M1Interval.minPair a b)).1 : ℝ) -
      ((M1Interval.minIntercept mP mN l (M1Interval.minPair a b)).2 : ℝ) ≤ (b.1 : ℝ) - (b.2 : ℝ)) :=
  ⟨(minIntercept_le mP mN l (M1Interval.minPair a b)).1.trans (minPair_le_left a b),
   (minIntercept_le mP mN l (M1Interval.minPair a b)).1.trans (minPair_le_right a b)⟩

private theorem lowerLine_hpt_gen (knots : List ℕ) (lo hi mP mN : ℕ) :
    let a0 := M1Interval.minPair (M1Interval.interceptAt mP mN lo) (M1Interval.interceptAt mP mN hi)
    let inner := knots.filter (fun xk => Nat.ble (lo + 1) xk && Nat.ble (xk + 1) hi)
    let res := M1Interval.minIntercept mP mN inner a0
    ∀ x : ℕ, (x = lo ∨ x = hi ∨ (x ∈ knots ∧ lo < x ∧ x < hi)) →
      ((res.1 : ℝ) - (res.2 : ℝ)) / U + (((mP : ℝ) - (mN : ℝ)) / U) * ((x : ℝ) / U) ≤
        m1Profile ((x : ℝ) / U) := by
  intro a0 inner res x hx
  have ha_le : ((res.1 : ℝ) - (res.2 : ℝ)) / U ≤
      (((M1Interval.interceptAt mP mN x).1 : ℝ) - ((M1Interval.interceptAt mP mN x).2 : ℝ)) / U := by
    apply div_le_div_of_nonneg_right _ U_pos.le
    rcases hx with rfl | rfl | ⟨hmem, h1, h2⟩
    · exact (minIntercept_minPair_le mP mN inner (M1Interval.interceptAt mP mN x) (M1Interval.interceptAt mP mN hi)).1
    · exact (minIntercept_minPair_le mP mN inner (M1Interval.interceptAt mP mN lo) (M1Interval.interceptAt mP mN x)).2
    · apply (minIntercept_le mP mN inner a0).2 x
      rw [List.mem_filter]
      exact ⟨hmem, by simp [Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le h2]⟩
  exact (add_le_add ha_le le_rfl).trans (interceptAt_le mP mN x)

private theorem lowerLine_le {lo hi : ℕ} (_hle : lo ≤ hi) {u : ℝ}
    (hlo : (lo : ℝ) / U ≤ u) (hhi : u ≤ (hi : ℝ) / U) :
    let ll := M1Interval.lowerLine lo hi
    ((ll.1 : ℝ) - (ll.2.1 : ℝ)) / U + (((ll.2.2.1 : ℝ) - (ll.2.2.2 : ℝ)) / U) * u ≤ m1Profile u := by
  unfold M1Interval.lowerLine
  dsimp only
  exact lowerLine_of_intercept hlo hhi (lowerLine_hpt_gen M1Interval.certKnots lo hi _ _)

/-! ## Section 4: 2D Bilinear Interpolation Error and Exact Second Derivatives -/

private theorem linear_interp_upper_bound {f f' f'' : ℝ → ℝ} {a b M x : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M) (hx : x ∈ Set.Icc a b)
    (hd1 : ∀ z ∈ Set.Icc a b, HasDerivAt f (f' z) z)
    (hd2 : ∀ z ∈ Set.Icc a b, HasDerivAt f' (f'' z) z)
    (hlow : ∀ z ∈ Set.Icc a b, -M ≤ f'' z) :
    f x ≤ (if a = b then f a else ((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b) +
      M * (b - a) ^ 2 / 8 := by
  rcases hab.eq_or_lt with rfl | hlt
  · have hxa : x = a := le_antisymm hx.2 hx.1
    simp [hxa]
  simp only [hlt.ne, ↓reduceIte]
  rcases hx.1.eq_or_lt with hax_eq | hax
  · rw [← hax_eq]
    have h1 : (b - a) / (b - a) = 1 := div_self (sub_pos.mpr hlt).ne'
    rw [h1, sub_self, zero_div, one_mul, zero_mul, add_zero]
    nlinarith [sq_nonneg (b - a)]
  rcases hx.2.eq_or_lt with hxb_eq | hxb
  · rw [hxb_eq]
    have h1 : (b - a) / (b - a) = 1 := div_self (sub_pos.mpr hlt).ne'
    rw [sub_self, zero_div, zero_mul, zero_add, h1, one_mul]
    nlinarith [sq_nonneg (b - a)]
  let g (z : ℝ) := f z + M / 2 * z ^ 2
  let g' (z : ℝ) := f' z + M * z
  let g'' (z : ℝ) := f'' z + M
  have hgd1 : ∀ z ∈ Set.Icc a b, HasDerivAt g (g' z) z := fun z hz => by
    convert (hd1 z hz).add ((hasDerivAt_pow 2 z).const_mul (M / 2)) using 1
    dsimp [g']; ring
  have hgd2 : ∀ z ∈ Set.Icc a b, HasDerivAt g' (g'' z) z := fun z hz => by
    convert (hd2 z hz).add ((hasDerivAt_id' z).const_mul M) using 1
    dsimp [g'']; ring
  have hg'_mono : MonotoneOn g' (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun z hz => (hgd2 z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hgd2 z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [(hgd2 z (interior_subset hz)).deriv]
        dsimp [g'']; linarith [hlow z (interior_subset hz)])
  obtain ⟨ξ₁, hξ₁, heq₁⟩ := exists_hasDerivAt_eq_slope g g' hax
    (fun z hz => (hgd1 z ⟨hz.1, hz.2.trans hx.2⟩).continuousAt.continuousWithinAt)
    (fun z hz => hgd1 z ⟨hz.1.le, hz.2.le.trans hx.2⟩)
  obtain ⟨ξ₂, hξ₂, heq₂⟩ := exists_hasDerivAt_eq_slope g g' hxb
    (fun z hz => (hgd1 z ⟨hx.1.trans hz.1, hz.2⟩).continuousAt.continuousWithinAt)
    (fun z hz => hgd1 z ⟨hx.1.trans hz.1.le, hz.2.le⟩)
  have hslope : g' ξ₁ ≤ g' ξ₂ :=
    hg'_mono ⟨hξ₁.1.le, hξ₁.2.le.trans hx.2⟩ ⟨hx.1.trans hξ₂.1.le, hξ₂.2.le⟩ (hξ₁.2.trans hξ₂.1).le
  rw [heq₁, heq₂] at hslope
  have haxp : 0 < x - a := sub_pos.mpr hax
  have hxbp : 0 < b - x := sub_pos.mpr hxb
  have hba : 0 < b - a := sub_pos.mpr hlt
  have hcross : (g x - g a) * (b - x) ≤ (g b - g x) * (x - a) := by
    have := (div_le_div_iff₀ haxp hxbp).1 hslope
    linarith
  have hquad : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by
    nlinarith [sq_nonneg (2 * x - a - b)]
  have hconv : g x * (b - a) ≤ (b - x) * g a + (x - a) * g b := by linarith
  have hident : ((b - x) * g a + (x - a) * g b) - g x * (b - a) =
      ((b - x) * f a + (x - a) * f b) - f x * (b - a) +
      M / 2 * (b - a) * ((x - a) * (b - x)) := by
    dsimp [g]; ring
  have hfx_ba : f x * (b - a) ≤ (b - x) * f a + (x - a) * f b +
      M / 2 * (b - a) * ((x - a) * (b - x)) := by linarith
  have hfx : f x ≤ ((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b +
      M / 2 * ((x - a) * (b - x)) := by
    apply le_of_mul_le_mul_right _ hba
    have : (((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b +
        M / 2 * ((x - a) * (b - x))) * (b - a) =
        (b - x) * f a + (x - a) * f b + M / 2 * (b - a) * ((x - a) * (b - x)) := by
      field_simp [hba.ne']
    linarith
  nlinarith

private theorem bilinear_upper_bound {f : ℝ → ℝ → ℝ}
    {fu fuu ft ftt : ℝ → ℝ → ℝ} {tl th ul uh Muu Mtt B : ℝ}
    (ht : tl ≤ th) (hu : ul ≤ uh) (hMuu : 0 ≤ Muu) (hMtt : 0 ≤ Mtt)
    (hdu1 : ∀ t ∈ Set.Icc tl th, ∀ u ∈ Set.Icc ul uh, HasDerivAt (f t) (fu t u) u)
    (hdu2 : ∀ t ∈ Set.Icc tl th, ∀ u ∈ Set.Icc ul uh, HasDerivAt (fu t) (fuu t u) u)
    (hlowU : ∀ t ∈ Set.Icc tl th, ∀ u ∈ Set.Icc ul uh, -Muu ≤ fuu t u)
    (hdt1 : ∀ u ∈ Set.Icc ul uh, ∀ t ∈ Set.Icc tl th, HasDerivAt (fun s => f s u) (ft t u) t)
    (hdt2 : ∀ u ∈ Set.Icc ul uh, ∀ t ∈ Set.Icc tl th, HasDerivAt (fun s => ft s u) (ftt t u) t)
    (hlowT : ∀ u ∈ Set.Icc ul uh, ∀ t ∈ Set.Icc tl th, -Mtt ≤ ftt t u)
    (h00 : f tl ul + (Muu * (uh - ul) ^ 2 / 8 + Mtt * (th - tl) ^ 2 / 8) ≤ B)
    (h01 : f tl uh + (Muu * (uh - ul) ^ 2 / 8 + Mtt * (th - tl) ^ 2 / 8) ≤ B)
    (h10 : f th ul + (Muu * (uh - ul) ^ 2 / 8 + Mtt * (th - tl) ^ 2 / 8) ≤ B)
    (h11 : f th uh + (Muu * (uh - ul) ^ 2 / 8 + Mtt * (th - tl) ^ 2 / 8) ≤ B)
    {t u : ℝ} (ht_mem : t ∈ Set.Icc tl th) (hu_mem : u ∈ Set.Icc ul uh) :
    f t u ≤ B := by
  have h1 := linear_interp_upper_bound hu hMuu hu_mem (hdu1 t ht_mem) (hdu2 t ht_mem) (hlowU t ht_mem)
  have htl := linear_interp_upper_bound ht hMtt ht_mem
    (hdt1 ul ⟨le_rfl, hu⟩) (hdt2 ul ⟨le_rfl, hu⟩) (hlowT ul ⟨le_rfl, hu⟩)
  have hth := linear_interp_upper_bound ht hMtt ht_mem
    (hdt1 uh ⟨hu, le_rfl⟩) (hdt2 uh ⟨hu, le_rfl⟩) (hlowT uh ⟨hu, le_rfl⟩)
  have hmax_edge : ∀ (v : ℝ), v ∈ Set.Icc ul uh →
      (if tl = th then f tl v else ((th - t) / (th - tl)) * f tl v + ((t - tl) / (th - tl)) * f th v) ≤
      max (f tl v) (f th v) := by
    intro v _
    split
    · exact le_max_left _ _
    · rename_i hne
      have hlt : tl < th := lt_of_le_of_ne ht hne
      have h1' : 0 ≤ (th - t) / (th - tl) := div_nonneg (sub_nonneg.mpr ht_mem.2) (sub_pos.mpr hlt).le
      have h2' : 0 ≤ (t - tl) / (th - tl) := div_nonneg (sub_nonneg.mpr ht_mem.1) (sub_pos.mpr hlt).le
      have hsum : (th - t) / (th - tl) + (t - tl) / (th - tl) = 1 := by
        field_simp [(sub_pos.mpr hlt).ne']; ring
      calc ((th - t) / (th - tl)) * f tl v + ((t - tl) / (th - tl)) * f th v
          ≤ ((th - t) / (th - tl)) * max (f tl v) (f th v) + ((t - tl) / (th - tl)) * max (f tl v) (f th v) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1')
              (mul_le_mul_of_nonneg_left (le_max_right _ _) h2')
        _ = max (f tl v) (f th v) := by rw [← add_mul, hsum, one_mul]
  have hl_bd : f t ul ≤ max (f tl ul) (f th ul) + Mtt * (th - tl) ^ 2 / 8 :=
    htl.trans (add_le_add (hmax_edge ul ⟨le_rfl, hu⟩) le_rfl)
  have hh_bd : f t uh ≤ max (f tl uh) (f th uh) + Mtt * (th - tl) ^ 2 / 8 :=
    hth.trans (add_le_add (hmax_edge uh ⟨hu, le_rfl⟩) le_rfl)
  set M4 := max (max (f tl ul) (f th ul)) (max (f tl uh) (f th uh))
  have hl_bd' : f t ul ≤ M4 + Mtt * (th - tl) ^ 2 / 8 :=
    hl_bd.trans (add_le_add (le_max_left _ _) le_rfl)
  have hh_bd' : f t uh ≤ M4 + Mtt * (th - tl) ^ 2 / 8 :=
    hh_bd.trans (add_le_add (le_max_right _ _) le_rfl)
  have hM4 : M4 + (Muu * (uh - ul) ^ 2 / 8 + Mtt * (th - tl) ^ 2 / 8) ≤ B := by
    dsimp [M4]
    have h12 : max (f tl ul) (f th ul) ≤ B - (Muu * (uh - ul) ^ 2 / 8 + Mtt * (th - tl) ^ 2 / 8) :=
      max_le (by linarith) (by linarith)
    have h34 : max (f tl uh) (f th uh) ≤ B - (Muu * (uh - ul) ^ 2 / 8 + Mtt * (th - tl) ^ 2 / 8) :=
      max_le (by linarith) (by linarith)
    have hall := max_le h12 h34
    linarith
  split at h1
  · linarith
  · rename_i hne
    have hlt : ul < uh := lt_of_le_of_ne hu hne
    have h1' : 0 ≤ (uh - u) / (uh - ul) := div_nonneg (sub_nonneg.mpr hu_mem.2) (sub_pos.mpr hlt).le
    have h2' : 0 ≤ (u - ul) / (uh - ul) := div_nonneg (sub_nonneg.mpr hu_mem.1) (sub_pos.mpr hlt).le
    have hsum : (uh - u) / (uh - ul) + (u - ul) / (uh - ul) = 1 := by
      field_simp [(sub_pos.mpr hlt).ne']; ring
    have hcomb : ((uh - u) / (uh - ul)) * f t ul + ((u - ul) / (uh - ul)) * f t uh ≤
        M4 + Mtt * (th - tl) ^ 2 / 8 := by
      calc _ ≤ ((uh - u) / (uh - ul)) * (M4 + Mtt * (th - tl) ^ 2 / 8) +
               ((u - ul) / (uh - ul)) * (M4 + Mtt * (th - tl) ^ 2 / 8) :=
            add_le_add (mul_le_mul_of_nonneg_left hl_bd' h1') (mul_le_mul_of_nonneg_left hh_bd' h2')
        _ = M4 + Mtt * (th - tl) ^ 2 / 8 := by rw [← add_mul, hsum, one_mul]
    linarith

-- Analytic kernel helpers for a single term (p, q)
private def kD (p q t : ℝ) : ℝ := p ^ 2 + q ^ 2 * t ^ 2
private def kR (p q t : ℝ) : ℝ := 2 * p * q / kD p q t
private def kV (p q t : ℝ) : ℝ := p ^ 2 * q ^ 2 * t ^ 2 / kD p q t
private def kC (p q t : ℝ) : ℝ := p ^ 2 / kD p q t
private def phi (x : ℝ) : ℝ := (1 - x / 3) * Real.exp (-x / 2)

private def termKernel (p q t u : ℝ) : ℝ :=
  t ^ 6 * u * kR p q t ^ (5/2 : ℝ) * phi (kV p q t * u ^ 2)

private theorem gaussMellinKernel_eq_termKernel {p q t u : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) :
    2 * t ^ 3 * u * gaussMellinKernel p q 1 t u = 2 * termKernel p q t u := by
  rw [gaussMellinKernel_slice p q t u ht]
  have hd : 0 < kD p q t := by unfold kD; positivity
  have hv_eq : (p⁻¹ ^ 2 + (t * q)⁻¹ ^ 2)⁻¹ = kV p q t := by
    unfold kV kD; field_simp [hp.ne', hq.ne', ht.ne', hd.ne']; ring
  rw [hv_eq]
  have hr_eq : 2 * kV p q t / (p * q) = t ^ 2 * kR p q t := by
    unfold kV kR kD; field_simp [hp.ne', hq.ne', hd.ne']
  rw [hr_eq, Real.mul_rpow (sq_nonneg t) (by unfold kR; positivity)]
  have ht2 : (t ^ 2) ^ (5/2 : ℝ) = t ^ 5 := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]; norm_num
  rw [ht2]
  unfold termKernel phi
  field_simp [ht.ne']

private theorem kR_rpow_eq_sq_sqrt {p q t : ℝ} (hp : 0 < p) (hq : 0 < q) :
    kR p q t ^ (5/2 : ℝ) = kR p q t ^ 2 * Real.sqrt (kR p q t) := by
  have hpos : 0 < kR p q t := by unfold kR kD; positivity
  rw [show (5/2 : ℝ) = (2 : ℕ) + (1/2 : ℝ) by norm_num, Real.rpow_add hpos,
      Real.rpow_natCast, Real.sqrt_eq_rpow]

private theorem termKernel_deriv_u (p q t u : ℝ) :
    let v := kV p q t
    let x := v * u ^ 2
    HasDerivAt (termKernel p q t) (t ^ 6 * kR p q t ^ (5/2 : ℝ) * (1 - 2 * x + x ^ 2 / 3) * Real.exp (-x / 2)) u ∧
    HasDerivAt (fun z => t ^ 6 * kR p q t ^ (5/2 : ℝ) *
      (1 - 2 * (v * z ^ 2) + (v * z ^ 2) ^ 2 / 3) * Real.exp (-(v * z ^ 2) / 2))
      (t ^ 6 * u * kR p q t ^ (5/2 : ℝ) * v * (10 * x / 3 - (5 + x ^ 2 / 3)) * Real.exp (-x / 2)) u := by
  intro v x
  have hsq : HasDerivAt (fun z => v * z ^ 2) (2 * v * u) u := by
    convert (hasDerivAt_pow 2 u).const_mul v using 1; ring
  have he : HasDerivAt (fun z => Real.exp (-(v * z ^ 2) / 2))
      (Real.exp (-(v * u ^ 2) / 2) * (-v * u)) u := by
    have hneg : HasDerivAt (fun z => -(v * z ^ 2) / 2) (-v * u) u := by
      convert (hsq.const_mul (-1 / 2 : ℝ)) using 1
      · ext z; ring
      · ring
    exact hneg.exp
  have h1 : HasDerivAt (fun z => z * ((1 - v * z ^ 2 / 3) * Real.exp (-(v * z ^ 2) / 2)))
      ((1 - 2 * (v * u ^ 2) + (v * u ^ 2) ^ 2 / 3) * Real.exp (-(v * u ^ 2) / 2)) u := by
    have hp : HasDerivAt (fun z => 1 - v * z ^ 2 / 3) (-(2 * v * u) / 3) u := by
      convert (hasDerivAt_const u (1:ℝ)).sub (hsq.div_const 3) using 1; ring
    convert (hasDerivAt_id' u).mul (hp.mul he) using 1
    simp only [Pi.mul_apply]; ring
  have h2 : HasDerivAt (fun z => (1 - 2 * (v * z ^ 2) + (v * z ^ 2) ^ 2 / 3) * Real.exp (-(v * z ^ 2) / 2))
      (u * v * (10 * (v * u ^ 2) / 3 - (5 + (v * u ^ 2) ^ 2 / 3)) * Real.exp (-(v * u ^ 2) / 2)) u := by
    have hp : HasDerivAt (fun z => 1 - 2 * (v * z ^ 2) + (v * z ^ 2) ^ 2 / 3)
        (-2 * (2 * v * u) + 2 * (v * u ^ 2) * (2 * v * u) / 3) u := by
      have hsq2 : HasDerivAt (fun z => (v * z ^ 2) ^ 2) (2 * (v * u ^ 2) * (2 * v * u)) u := by
        convert (hsq.pow 2) using 1; norm_num
      convert ((hasDerivAt_const u (1:ℝ)).sub (hsq.const_mul 2)).add (hsq2.div_const 3) using 1; ring
    convert hp.mul he using 1; ring
  constructor
  · have hEq : termKernel p q t = fun z => (t ^ 6 * kR p q t ^ (5/2 : ℝ)) *
        (z * ((1 - v * z ^ 2 / 3) * Real.exp (-(v * z ^ 2) / 2))) := by
      ext z; unfold termKernel phi; ring
    rw [hEq]
    convert h1.const_mul (t ^ 6 * kR p q t ^ (5/2 : ℝ)) using 1; ring
  · have hEq : (fun z => t ^ 6 * kR p q t ^ (5/2 : ℝ) *
        (1 - 2 * (v * z ^ 2) + (v * z ^ 2) ^ 2 / 3) * Real.exp (-(v * z ^ 2) / 2)) =
        fun z => (t ^ 6 * kR p q t ^ (5/2 : ℝ)) *
          ((1 - 2 * (v * z ^ 2) + (v * z ^ 2) ^ 2 / 3) * Real.exp (-(v * z ^ 2) / 2)) := by
      ext z; ring
    rw [hEq]
    convert h2.const_mul (t ^ 6 * kR p q t ^ (5/2 : ℝ)) using 1; ring

private def termDeriv1T (p q t u : ℝ) : ℝ :=
  let c := kC p q t
  let x := kV p q t * u ^ 2
  t ^ 5 * u * kR p q t ^ (5/2 : ℝ) *
    ((1 + 5 * c) * (1 - x / 3) + c * x * (x - 5) / 3) * Real.exp (-x / 2)

private def termDeriv2T (p q t u : ℝ) : ℝ :=
  let c := kC p q t
  let x := kV p q t * u ^ 2
  t ^ 4 * u * kR p q t ^ (5/2 : ℝ) * (c / 3) *
    ((105 * c + 10 * x + 21 * c * x ^ 2) - (15 + 105 * c * x + x ^ 2 + c * x ^ 3)) *
    Real.exp (-x / 2)

private theorem termKernel_deriv_t {p q t u : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : 0 < t) :
    HasDerivAt (fun s => termKernel p q s u) (termDeriv1T p q t u) t ∧
    HasDerivAt (fun s => termDeriv1T p q s u) (termDeriv2T p q t u) t := by
  have hd_pos : 0 < kD p q t := by unfold kD; positivity
  have hr_pos : 0 < kR p q t := by unfold kR; positivity
  have hrel : q ^ 2 * t / kD p q t = (1 - kC p q t) / t := by
    unfold kC kD; field_simp [hd_pos.ne', ht.ne']; ring
  have hd_d : HasDerivAt (kD p q) (2 * q ^ 2 * t) t := by
    unfold kD
    convert (hasDerivAt_const t (p ^ 2)).add ((hasDerivAt_pow 2 t).const_mul (q ^ 2)) using 1; ring
  have hr_d : HasDerivAt (kR p q) (-2 * (1 - kC p q t) / t * kR p q t) t := by
    unfold kR
    convert (hasDerivAt_const t (2 * p * q)).div hd_d hd_pos.ne' using 1
    have : -(2 * p * q * (2 * q ^ 2 * t)) / kD p q t ^ 2 = -2 * (q ^ 2 * t / kD p q t) * (2 * p * q / kD p q t) := by
      field_simp [hd_pos.ne']
    rw [zero_mul, zero_sub, this, hrel]; ring
  have hr52_d : HasDerivAt (fun s => kR p q s ^ (5/2 : ℝ))
      (-5 * (1 - kC p q t) / t * kR p q t ^ (5/2 : ℝ)) t := by
    have hpow := hr_d.rpow_const (p := (5/2 : ℝ)) (Or.inl hr_pos.ne')
    have hsub : kR p q t ^ ((5/2 : ℝ) - 1) = kR p q t ^ (5/2 : ℝ) / kR p q t :=
      Real.rpow_sub_one hr_pos.ne' _
    rw [hsub] at hpow
    convert hpow using 1
    field_simp [hr_pos.ne', ht.ne']
  have hc_d : HasDerivAt (kC p q) (-2 * (1 - kC p q t) / t * kC p q t) t := by
    unfold kC
    convert (hasDerivAt_const t (p ^ 2)).div hd_d hd_pos.ne' using 1
    have : -(p ^ 2 * (2 * q ^ 2 * t)) / kD p q t ^ 2 = -2 * (q ^ 2 * t / kD p q t) * (p ^ 2 / kD p q t) := by
      field_simp [hd_pos.ne']
    rw [zero_mul, zero_sub, this, hrel]; unfold kC; ring
  have hx_d : HasDerivAt (fun s => kV p q s * u ^ 2)
      (2 * kC p q t / t * (kV p q t * u ^ 2)) t := by
    have hv_d : HasDerivAt (kV p q) (2 * p ^ 4 * q ^ 2 * t / kD p q t ^ 2) t := by
      unfold kV
      have hnum : HasDerivAt (fun s => p ^ 2 * q ^ 2 * s ^ 2) (2 * p ^ 2 * q ^ 2 * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul (p ^ 2 * q ^ 2) using 1; ring
      convert hnum.div hd_d hd_pos.ne' using 1
      unfold kD; field_simp [hd_pos.ne']; ring
    convert hv_d.mul_const (u ^ 2) using 1
    unfold kC kV; field_simp [hd_pos.ne', ht.ne']
  have he_d : HasDerivAt (fun s => Real.exp (-(kV p q s * u ^ 2) / 2))
      (-(kC p q t / t * (kV p q t * u ^ 2)) * Real.exp (-(kV p q t * u ^ 2) / 2)) t := by
    have hneg : HasDerivAt (fun s => -(kV p q s * u ^ 2) / 2)
        (-(kC p q t / t * (kV p q t * u ^ 2))) t := by
      convert (hx_d.const_mul (-1 / 2 : ℝ)) using 1
      · ext s; ring
      · ring
    convert hneg.exp using 1; ring
  constructor
  · -- First derivative in t
    have hp1 : HasDerivAt (fun s => s ^ 6 * u * kR p q s ^ (5/2 : ℝ))
        ((1 + 5 * kC p q t) * t ^ 5 * u * kR p q t ^ (5/2 : ℝ)) t := by
      convert ((hasDerivAt_pow 6 t).mul_const u).mul hr52_d using 1
      field_simp [ht.ne']; ring
    have hp2 : HasDerivAt (fun s => 1 - kV p q s * u ^ 2 / 3)
        (-(2 * kC p q t / t * (kV p q t * u ^ 2)) / 3) t := by
      convert (hasDerivAt_const t (1:ℝ)).sub (hx_d.div_const 3) using 1; ring
    have hprod := (hp1.mul hp2).mul he_d
    have hEq : (fun s => termKernel p q s u) =
        fun s => (s ^ 6 * u * kR p q s ^ (5/2 : ℝ)) * (1 - kV p q s * u ^ 2 / 3) *
          Real.exp (-(kV p q s * u ^ 2) / 2) := by
      ext s; unfold termKernel phi; ring
    rw [hEq]
    convert hprod using 1
    unfold termDeriv1T
    simp only [Pi.mul_apply]
    field_simp [ht.ne']; ring
  · -- Second derivative in t
    have hp1 : HasDerivAt (fun s => s ^ 5 * u * kR p q s ^ (5/2 : ℝ))
        (5 * kC p q t * t ^ 4 * u * kR p q t ^ (5/2 : ℝ)) t := by
      convert ((hasDerivAt_pow 5 t).mul_const u).mul hr52_d using 1
      field_simp [ht.ne']; ring
    let H1 (s : ℝ) := (1 + 5 * kC p q s) * (1 - kV p q s * u ^ 2 / 3) +
      kC p q s * (kV p q s * u ^ 2) * (kV p q s * u ^ 2 - 5) / 3
    have hH1_d : HasDerivAt H1
        ((5 * (-2 * (1 - kC p q t) / t * kC p q t)) * (1 - kV p q t * u ^ 2 / 3) +
          (1 + 5 * kC p q t) * (-(2 * kC p q t / t * (kV p q t * u ^ 2)) / 3) +
          (((-2 * (1 - kC p q t) / t * kC p q t) * (kV p q t * u ^ 2) +
            kC p q t * (2 * kC p q t / t * (kV p q t * u ^ 2))) * (kV p q t * u ^ 2 - 5) +
            kC p q t * (kV p q t * u ^ 2) * (2 * kC p q t / t * (kV p q t * u ^ 2))) / 3) t := by
      dsimp [H1]
      have ha : HasDerivAt (fun s => 1 + 5 * kC p q s) (5 * (-2 * (1 - kC p q t) / t * kC p q t)) t := by
        convert (hasDerivAt_const t (1:ℝ)).add (hc_d.const_mul 5) using 1; ring
      have hb : HasDerivAt (fun s => 1 - kV p q s * u ^ 2 / 3) (-(2 * kC p q t / t * (kV p q t * u ^ 2)) / 3) t := by
        convert (hasDerivAt_const t (1:ℝ)).sub (hx_d.div_const 3) using 1; ring
      have hc1 := (hc_d.mul hx_d).mul (hx_d.sub_const 5)
      exact (ha.mul hb).add (hc1.div_const 3)
    have hprod := (hp1.mul hH1_d).mul he_d
    have hEq : (fun s => termDeriv1T p q s u) =
        fun s => (s ^ 5 * u * kR p q s ^ (5/2 : ℝ)) * H1 s * Real.exp (-(kV p q s * u ^ 2) / 2) := by
      ext s; rfl
    rw [hEq]
    convert hprod using 1
    unfold termDeriv2T
    dsimp [H1]
    field_simp [ht.ne']; ring

/-! ## Section 5: Soundness of `accumTerm`, `checkBox`, `checkTree`, and `checkSegTrees` -/

private def cornerSum (l : List M1Interval.Term) (t u : ℝ) : ℝ :=
  (l.map fun tm => termWeight tm * kR (tm.p : ℝ) (tm.q : ℝ) t ^ (5/2 : ℝ) *
    phi (kV (tm.p : ℝ) (tm.q : ℝ) t * u ^ 2)).sum

private def guuSum (l : List M1Interval.Term) (t u : ℝ) : ℝ :=
  (l.map fun tm =>
    let v := kV (tm.p : ℝ) (tm.q : ℝ) t
    let x := v * u ^ 2
    termWeight tm * kR (tm.p : ℝ) (tm.q : ℝ) t ^ (5/2 : ℝ) * v *
      (10 * x / 3 - (5 + x ^ 2 / 3)) * Real.exp (-x / 2)).sum

private def gttSum (l : List M1Interval.Term) (t u : ℝ) : ℝ :=
  (l.map fun tm =>
    let c := kC (tm.p : ℝ) (tm.q : ℝ) t
    let x := kV (tm.p : ℝ) (tm.q : ℝ) t * u ^ 2
    termWeight tm * kR (tm.p : ℝ) (tm.q : ℝ) t ^ (5/2 : ℝ) * (c / 3) *
      ((105 * c + 10 * x + 21 * c * x ^ 2) - (15 + 105 * c * x + x ^ 2 + c * x ^ 3)) *
      Real.exp (-x / 2)).sum

private theorem cornerContrib_sound {tm : M1Interval.Term} {r52 e xB : M1Interval.NBox}
    {r_val e_val x_val : ℝ}
    (hr : NHas r52 r_val) (he : NHas e e_val) (hx : NHas xB x_val) :
    let k := M1Interval.cornerContrib tm.gAbs tm.gPos r52 e xB
    (termWeight tm * r_val * ((1 - x_val / 3) * e_val)) * U ≤ (k.1 : ℝ) - (k.2 : ℝ) := by
  dsimp only [M1Interval.cornerContrib, termWeight]
  have hsc : NHas (M1Interval.NBox.mul ⟨tm.gAbs, tm.gAbs⟩ (r52.mul e))
      (((tm.gAbs : ℝ) / U) * (r_val * e_val)) :=
    nhas_mul (nhas_pt tm.gAbs) (nhas_mul hr he)
  have hd : SHas (M1Interval.SBox.subNBox ⟨M1Interval.unit, M1Interval.unit⟩ (xB.divNat 3))
      (1 - x_val / 3) :=
    shas_subNBox (by simp [NHas, U]) (nhas_divNat hx (by decide))
  have hm := shas_mulNBoxRaw hsc hd
  cases hpos : tm.gPos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hlo := hm.1
    unfold M1Interval.SBox.mulNBoxRaw at hlo
    dsimp only at hlo
    have hEq : (-((tm.gAbs : ℝ) / U) * r_val * ((1 - x_val / 3) * e_val)) * U =
        -((((tm.gAbs : ℝ) / U) * (r_val * e_val) * (1 - x_val / 3)) * U) := by ring
    linarith
  · simp only [↓reduceIte]
    have hhi := hm.2
    unfold M1Interval.SBox.mulNBoxRaw at hhi
    dsimp only at hhi
    have hEq : ((tm.gAbs : ℝ) / U * r_val * ((1 - x_val / 3) * e_val)) * U =
        (((tm.gAbs : ℝ) / U) * (r_val * e_val) * (1 - x_val / 3)) * U := by ring
    linarith

private theorem loContrib_sound {tm : M1Interval.Term} {pref : M1Interval.NBox} {d : M1Interval.SBox}
    {p_val d_val : ℝ} (hp : NHas pref p_val) (hd : SHas d d_val) :
    let k := M1Interval.loContrib tm.gAbs tm.gPos pref d
    (k.1 : ℝ) - (k.2 : ℝ) ≤ (termWeight tm * p_val * d_val) * U := by
  dsimp only [M1Interval.loContrib, termWeight]
  have hsc : NHas (M1Interval.NBox.mul ⟨tm.gAbs, tm.gAbs⟩ pref) (((tm.gAbs : ℝ) / U) * p_val) :=
    nhas_mul (nhas_pt tm.gAbs) hp
  have hm := shas_mulNBoxRaw hsc hd
  cases hpos : tm.gPos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hhi := hm.2
    unfold M1Interval.SBox.mulNBoxRaw at hhi
    dsimp only at hhi
    have hEq : (-((tm.gAbs : ℝ) / U) * p_val * d_val) * U =
        -((((tm.gAbs : ℝ) / U) * p_val * d_val) * U) := by ring
    linarith
  · simp only [↓reduceIte]
    have hlo := hm.1
    unfold M1Interval.SBox.mulNBoxRaw at hlo
    dsimp only at hlo
    have hEq : ((tm.gAbs : ℝ) / U * p_val * d_val) * U =
        (((tm.gAbs : ℝ) / U) * p_val * d_val) * U := by ring
    linarith

private theorem accum_foldl_sound (l : List M1Interval.Term)
    (hl : ∀ tm ∈ l, 1 ≤ tm.p ∧ 1 ≤ tm.q)
    {tl th ul uh : ℕ} (htl : 0 < tl) (ht : tl ≤ th) (hu : ul ≤ uh)
    {tl2 th2 ul2 uh2 : M1Interval.NBox}
    (htl2 : NHas tl2 (((tl : ℝ) / U) ^ 2)) (hth2 : NHas th2 (((th : ℝ) / U) ^ 2))
    (hul2 : NHas ul2 (((ul : ℝ) / U) ^ 2)) (huh2 : NHas uh2 (((uh : ℝ) / U) ^ 2)) :
    let acc := l.foldl (M1Interval.accumTerm tl2 th2 ul2 uh2) M1Interval.zeroAcc
    cornerSum l ((tl : ℝ) / U) ((ul : ℝ) / U) * U ≤ (acc.g00P : ℝ) - (acc.g00N : ℝ) ∧
    cornerSum l ((tl : ℝ) / U) ((uh : ℝ) / U) * U ≤ (acc.g01P : ℝ) - (acc.g01N : ℝ) ∧
    cornerSum l ((th : ℝ) / U) ((ul : ℝ) / U) * U ≤ (acc.g10P : ℝ) - (acc.g10N : ℝ) ∧
    cornerSum l ((th : ℝ) / U) ((uh : ℝ) / U) * U ≤ (acc.g11P : ℝ) - (acc.g11N : ℝ) ∧
    (∀ t u, (tl : ℝ) / U ≤ t → t ≤ (th : ℝ) / U → (ul : ℝ) / U ≤ u → u ≤ (uh : ℝ) / U →
      (acc.guuP : ℝ) - (acc.guuN : ℝ) ≤ guuSum l t u * U ∧
      (acc.gttP : ℝ) - (acc.gttN : ℝ) ≤ gttSum l t u * U) := by
  have hgen : ∀ (init : M1Interval.Acc) (P00 P01 P10 P11 : ℝ) (Puu Ptt : ℝ → ℝ → ℝ),
      P00 * U ≤ (init.g00P : ℝ) - (init.g00N : ℝ) →
      P01 * U ≤ (init.g01P : ℝ) - (init.g01N : ℝ) →
      P10 * U ≤ (init.g10P : ℝ) - (init.g10N : ℝ) →
      P11 * U ≤ (init.g11P : ℝ) - (init.g11N : ℝ) →
      (∀ t u, (tl : ℝ) / U ≤ t → t ≤ (th : ℝ) / U → (ul : ℝ) / U ≤ u → u ≤ (uh : ℝ) / U →
        (init.guuP : ℝ) - (init.guuN : ℝ) ≤ Puu t u * U ∧
        (init.gttP : ℝ) - (init.gttN : ℝ) ≤ Ptt t u * U) →
      let acc := l.foldl (M1Interval.accumTerm tl2 th2 ul2 uh2) init
      (P00 + cornerSum l ((tl : ℝ) / U) ((ul : ℝ) / U)) * U ≤ (acc.g00P : ℝ) - (acc.g00N : ℝ) ∧
      (P01 + cornerSum l ((tl : ℝ) / U) ((uh : ℝ) / U)) * U ≤ (acc.g01P : ℝ) - (acc.g01N : ℝ) ∧
      (P10 + cornerSum l ((th : ℝ) / U) ((ul : ℝ) / U)) * U ≤ (acc.g10P : ℝ) - (acc.g10N : ℝ) ∧
      (P11 + cornerSum l ((th : ℝ) / U) ((uh : ℝ) / U)) * U ≤ (acc.g11P : ℝ) - (acc.g11N : ℝ) ∧
      (∀ t u, (tl : ℝ) / U ≤ t → t ≤ (th : ℝ) / U → (ul : ℝ) / U ≤ u → u ≤ (uh : ℝ) / U →
        (acc.guuP : ℝ) - (acc.guuN : ℝ) ≤ (Puu t u + guuSum l t u) * U ∧
        (acc.gttP : ℝ) - (acc.gttN : ℝ) ≤ (Ptt t u + gttSum l t u) * U) := by
    induction l with
    | nil =>
      intro init P00 P01 P10 P11 Puu Ptt h00 h01 h10 h11 h2
      simp only [List.foldl_nil, cornerSum, guuSum, gttSum, List.map_nil, List.sum_nil, add_zero]
      exact ⟨h00, h01, h10, h11, h2⟩
    | cons tm rest ih =>
      intro init P00 P01 P10 P11 Puu Ptt h00 h01 h10 h11 h2
      have htm := hl tm (by simp)
      have hp_pos : (0 : ℝ) < (tm.p : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one htm.1
      have hq_pos : (0 : ℝ) < (tm.q : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one htm.2
      have hp1 : (1 : ℝ) ≤ (tm.p : ℝ) := by exact_mod_cast htm.1
      set p : ℝ := (tm.p : ℝ); set q : ℝ := (tm.q : ℝ)
      set tlr : ℝ := (tl : ℝ) / U; set thr : ℝ := (th : ℝ) / U
      set ulr : ℝ := (ul : ℝ) / U; set uhr : ℝ := (uh : ℝ) / U
      have htl_pos : 0 < tlr := div_pos (by exact_mod_cast htl) U_pos
      have htl_le_th : tlr ≤ thr := div_le_div_of_nonneg_right (by exact_mod_cast ht) U_pos.le
      have hul_nonneg : 0 ≤ ulr := div_nonneg (Nat.cast_nonneg _) U_pos.le
      have hul_le_uh : ulr ≤ uhr := div_le_div_of_nonneg_right (by exact_mod_cast hu) U_pos.le
      -- Establish enclosures for accumTerm intermediates
      set p2 := tm.p * tm.p; set q2 := tm.q * tm.q
      set dl : M1Interval.NBox := ⟨p2 * M1Interval.unit + q2 * tl2.lo, p2 * M1Interval.unit + q2 * tl2.hi⟩
      set dh : M1Interval.NBox := ⟨p2 * M1Interval.unit + q2 * th2.lo, p2 * M1Interval.unit + q2 * th2.hi⟩
      have hdl : NHas dl (kD p q tlr) := by
        have := nhas_add (show NHas ⟨p2 * M1Interval.unit, p2 * M1Interval.unit⟩ (p ^ 2) by
          simp [NHas, p2, p, U, sq]) (nhas_scale q2 htl2)
        simpa [dl, M1Interval.NBox.add, M1Interval.NBox.scale, kD, q2, q, sq] using this
      have hdh : NHas dh (kD p q thr) := by
        have := nhas_add (show NHas ⟨p2 * M1Interval.unit, p2 * M1Interval.unit⟩ (p ^ 2) by
          simp [NHas, p2, p, U, sq]) (nhas_scale q2 hth2)
        simpa [dh, M1Interval.NBox.add, M1Interval.NBox.scale, kD, q2, q, sq] using this
      have hdl_ge1 : 1 ≤ kD p q tlr := by unfold kD; nlinarith [sq_nonneg (q * tlr)]
      have hdh_ge1 : 1 ≤ kD p q thr := by unfold kD; nlinarith [sq_nonneg (q * thr)]
      have hinv_dl : NHas dl.recipGe1 (kD p q tlr)⁻¹ := nhas_recipGe1 hdl hdl_ge1
      have hinv_dh : NHas dh.recipGe1 (kD p q thr)⁻¹ := nhas_recipGe1 hdh hdh_ge1
      have hrl : NHas (dl.recipGe1.scale (2 * tm.p * tm.q)) (kR p q tlr) := by
        simpa [kR, div_eq_mul_inv, p, q, mul_assoc] using nhas_scale (2 * tm.p * tm.q) hinv_dl
      have hrh : NHas (dh.recipGe1.scale (2 * tm.p * tm.q)) (kR p q thr) := by
        simpa [kR, div_eq_mul_inv, p, q, mul_assoc] using nhas_scale (2 * tm.p * tm.q) hinv_dh
      set rl := dl.recipGe1.scale (2 * tm.p * tm.q)
      set rh := dh.recipGe1.scale (2 * tm.p * tm.q)
      set r52_l := (rl.mul rl).mul rl.root
      set r52_h := (rh.mul rh).mul rh.root
      have hr52_l : NHas r52_l (kR p q tlr ^ (5/2 : ℝ)) := by
        rw [kR_rpow_eq_sq_sqrt hp_pos hq_pos, sq]
        exact nhas_mul (nhas_mul hrl hrl) (nhas_root hrl)
      have hr52_h : NHas r52_h (kR p q thr ^ (5/2 : ℝ)) := by
        rw [kR_rpow_eq_sq_sqrt hp_pos hq_pos, sq]
        exact nhas_mul (nhas_mul hrh hrh) (nhas_root hrh)
      set vl := (tl2.scale (p2 * q2)).mul dl.recipGe1
      set vh := (th2.scale (p2 * q2)).mul dh.recipGe1
      have hvl : NHas vl (kV p q tlr) := by
        dsimp [vl]
        simpa [kV, div_eq_mul_inv, p2, q2, p, q, sq, mul_assoc] using
          nhas_mul (nhas_scale (p2 * q2) htl2) hinv_dl
      have hvh : NHas vh (kV p q thr) := by
        dsimp [vh]
        simpa [kV, div_eq_mul_inv, p2, q2, p, q, sq, mul_assoc] using
          nhas_mul (nhas_scale (p2 * q2) hth2) hinv_dh
      set x00 := vl.mul ul2; set x01 := vl.mul uh2
      set x10 := vh.mul ul2; set x11 := vh.mul uh2
      have hx00 : NHas x00 (kV p q tlr * ulr ^ 2) := nhas_mul hvl hul2
      have hx01 : NHas x01 (kV p q tlr * uhr ^ 2) := nhas_mul hvl huh2
      have hx10 : NHas x10 (kV p q thr * ulr ^ 2) := nhas_mul hvh hul2
      have hx11 : NHas x11 (kV p q thr * uhr ^ 2) := nhas_mul hvh huh2
      set e00 := (x00.divNat 2).expNeg; set e01 := (x01.divNat 2).expNeg
      set e10 := (x10.divNat 2).expNeg; set e11 := (x11.divNat 2).expNeg
      have he00 : NHas e00 (Real.exp (-(kV p q tlr * ulr ^ 2) / 2)) := by
        dsimp [e00]
        convert nhas_expNeg (nhas_divNat (k := 2) hx00 (by decide)) using 1
        congr 1; push_cast; ring
      have he01 : NHas e01 (Real.exp (-(kV p q tlr * uhr ^ 2) / 2)) := by
        dsimp [e01]
        convert nhas_expNeg (nhas_divNat (k := 2) hx01 (by decide)) using 1
        congr 1; push_cast; ring
      have he10 : NHas e10 (Real.exp (-(kV p q thr * ulr ^ 2) / 2)) := by
        dsimp [e10]
        convert nhas_expNeg (nhas_divNat (k := 2) hx10 (by decide)) using 1
        congr 1; push_cast; ring
      have he11 : NHas e11 (Real.exp (-(kV p q thr * uhr ^ 2) / 2)) := by
        dsimp [e11]
        convert nhas_expNeg (nhas_divNat (k := 2) hx11 (by decide)) using 1
        congr 1; push_cast; ring
      have hk00 := cornerContrib_sound (tm := tm) hr52_l he00 hx00
      have hk01 := cornerContrib_sound (tm := tm) hr52_l he01 hx01
      have hk10 := cornerContrib_sound (tm := tm) hr52_h he10 hx10
      have hk11 := cornerContrib_sound (tm := tm) hr52_h he11 hx11
      -- Step to rest via ih
      have hstep := ih (fun t ht' => hl t (by simp [ht']))
        (M1Interval.accumTerm tl2 th2 ul2 uh2 init tm)
        (P00 + termWeight tm * kR p q tlr ^ (5/2 : ℝ) * phi (kV p q tlr * ulr ^ 2))
        (P01 + termWeight tm * kR p q tlr ^ (5/2 : ℝ) * phi (kV p q tlr * uhr ^ 2))
        (P10 + termWeight tm * kR p q thr ^ (5/2 : ℝ) * phi (kV p q thr * ulr ^ 2))
        (P11 + termWeight tm * kR p q thr ^ (5/2 : ℝ) * phi (kV p q thr * uhr ^ 2))
        (fun t u => Puu t u + termWeight tm * kR p q t ^ (5/2 : ℝ) * kV p q t *
          (10 * (kV p q t * u ^ 2) / 3 - (5 + (kV p q t * u ^ 2) ^ 2 / 3)) *
          Real.exp (-(kV p q t * u ^ 2) / 2))
        (fun t u => Ptt t u + termWeight tm * kR p q t ^ (5/2 : ℝ) * (kC p q t / 3) *
          ((105 * kC p q t + 10 * (kV p q t * u ^ 2) + 21 * kC p q t * (kV p q t * u ^ 2) ^ 2) -
           (15 + 105 * kC p q t * (kV p q t * u ^ 2) + (kV p q t * u ^ 2) ^ 2 +
            kC p q t * (kV p q t * u ^ 2) ^ 3)) * Real.exp (-(kV p q t * u ^ 2) / 2))
        (by dsimp [M1Interval.accumTerm]; push_cast; unfold phi; linarith)
        (by dsimp [M1Interval.accumTerm]; push_cast; unfold phi; linarith)
        (by dsimp [M1Interval.accumTerm]; push_cast; unfold phi; linarith)
        (by dsimp [M1Interval.accumTerm]; push_cast; unfold phi; linarith)
        (by
          intro t u ht1 ht2 hu1 hu2
          have ht_pos : 0 < t := htl_pos.trans_le ht1
          have hu_nn : 0 ≤ u := hul_nonneg.trans hu1
          -- Monotonicity of kD, kR, kV, kC, x, exp(-x/2) on [tlr, thr] × [ulr, uhr]
          have hd_mono1 : kD p q tlr ≤ kD p q t := by
            unfold kD; gcongr
          have hd_mono2 : kD p q t ≤ kD p q thr := by
            unfold kD; gcongr
          have hr_mono1 : kR p q thr ≤ kR p q t := by
            unfold kR; exact div_le_div_of_nonneg_left (by positivity) (by unfold kD; positivity) hd_mono2
          have hr_mono2 : kR p q t ≤ kR p q tlr := by
            unfold kR; exact div_le_div_of_nonneg_left (by positivity) (by unfold kD; positivity) hd_mono1
          have hr52_box : NHas ⟨r52_h.lo, r52_l.hi⟩ (kR p q t ^ (5/2 : ℝ)) := by
            constructor
            · exact hr52_h.1.trans (mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (by unfold kR kD; positivity) hr_mono1 (by norm_num)) U_pos.le)
            · exact (mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (by unfold kR kD; positivity) hr_mono2 (by norm_num)) U_pos.le).trans hr52_l.2
          have hv_mono1 : kV p q tlr ≤ kV p q t := by
            unfold kV kD
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hsq : tlr ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ htl_pos.le ht1 2
            have hdiff : (p ^ 2 * q ^ 2 * t ^ 2) * (p ^ 2 + q ^ 2 * tlr ^ 2) -
                (p ^ 2 * q ^ 2 * tlr ^ 2) * (p ^ 2 + q ^ 2 * t ^ 2) =
                p ^ 4 * q ^ 2 * (t ^ 2 - tlr ^ 2) := by ring
            have hnn : 0 ≤ p ^ 4 * q ^ 2 * (t ^ 2 - tlr ^ 2) :=
              mul_nonneg (by positivity) (sub_nonneg.mpr hsq)
            linarith
          have hv_mono2 : kV p q t ≤ kV p q thr := by
            unfold kV kD
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hsq : t ^ 2 ≤ thr ^ 2 := pow_le_pow_left₀ ht_pos.le ht2 2
            have hdiff : (p ^ 2 * q ^ 2 * thr ^ 2) * (p ^ 2 + q ^ 2 * t ^ 2) -
                (p ^ 2 * q ^ 2 * t ^ 2) * (p ^ 2 + q ^ 2 * thr ^ 2) =
                p ^ 4 * q ^ 2 * (thr ^ 2 - t ^ 2) := by ring
            have hnn : 0 ≤ p ^ 4 * q ^ 2 * (thr ^ 2 - t ^ 2) :=
              mul_nonneg (by positivity) (sub_nonneg.mpr hsq)
            linarith
          have hv_box : NHas ⟨vl.lo, vh.hi⟩ (kV p q t) :=
            ⟨hvl.1.trans (mul_le_mul_of_nonneg_right hv_mono1 U_pos.le),
             (mul_le_mul_of_nonneg_right hv_mono2 U_pos.le).trans hvh.2⟩
          have hx_mono1 : kV p q tlr * ulr ^ 2 ≤ kV p q t * u ^ 2 :=
            mul_le_mul hv_mono1 (pow_le_pow_left₀ hul_nonneg hu1 2) (sq_nonneg _) (by unfold kV kD; positivity)
          have hx_mono2 : kV p q t * u ^ 2 ≤ kV p q thr * uhr ^ 2 :=
            mul_le_mul hv_mono2 (pow_le_pow_left₀ hu_nn hu2 2) (sq_nonneg _) (by unfold kV kD; positivity)
          set x_box : M1Interval.NBox := ⟨x00.lo, x11.hi⟩
          set ex : M1Interval.NBox := ⟨e11.lo, e00.hi⟩
          have hx_box : NHas x_box (kV p q t * u ^ 2) :=
            ⟨hx00.1.trans (mul_le_mul_of_nonneg_right hx_mono1 U_pos.le),
             (mul_le_mul_of_nonneg_right hx_mono2 U_pos.le).trans hx11.2⟩
          have hex : NHas ex (Real.exp (-(kV p q t * u ^ 2) / 2)) :=
            ⟨he11.1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) U_pos.le),
             (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) U_pos.le).trans he00.2⟩
          have hx2 : NHas (x_box.mul x_box) ((kV p q t * u ^ 2) ^ 2) := by
            rw [sq]; exact nhas_mul hx_box hx_box
          have hx3 : NHas ((x_box.mul x_box).mul x_box) ((kV p q t * u ^ 2) ^ 3) := by
            rw [pow_succ]; exact nhas_mul hx2 hx_box
          -- guu contribution
          have hpu2 : SHas (M1Interval.SBox.subNBox ((x_box.scale 10).divNat 3)
              (M1Interval.NBox.add ⟨5 * M1Interval.unit, 5 * M1Interval.unit⟩ ((x_box.mul x_box).divNat 3)))
              (10 * (kV p q t * u ^ 2) / 3 - (5 + (kV p q t * u ^ 2) ^ 2 / 3)) := by
            apply shas_subNBox
            · convert nhas_divNat (k := 3) (nhas_scale 10 hx_box) (by decide) using 1
            · exact nhas_add (by simp [NHas, U]) (nhas_divNat hx2 (by decide))
          have hpref_u : NHas ((M1Interval.NBox.mk r52_h.lo r52_l.hi).mul ⟨vl.lo, vh.hi⟩ |>.mul ex)
              (kR p q t ^ (5/2 : ℝ) * kV p q t * Real.exp (-(kV p q t * u ^ 2) / 2)) :=
            nhas_mul (nhas_mul hr52_box hv_box) hex
          have hku := loContrib_sound (tm := tm) hpref_u hpu2
          -- gtt contribution
          set c_box : M1Interval.NBox := ⟨p2 * dh.recipGe1.lo, p2 * dl.recipGe1.hi⟩
          have hc_box : NHas c_box (kC p q t) := by
            have hcl : NHas (dh.recipGe1.scale p2) (kC p q thr) := by
              simpa [kC, div_eq_mul_inv, p2, p, sq] using nhas_scale p2 hinv_dh
            have hch : NHas (dl.recipGe1.scale p2) (kC p q tlr) := by
              simpa [kC, div_eq_mul_inv, p2, p, sq] using nhas_scale p2 hinv_dl
            have hc1 : kC p q thr ≤ kC p q t :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by unfold kD; positivity) hd_mono2
            have hc2 : kC p q t ≤ kC p q tlr :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by unfold kD; positivity) hd_mono1
            exact ⟨hcl.1.trans (mul_le_mul_of_nonneg_right hc1 U_pos.le),
                   (mul_le_mul_of_nonneg_right hc2 U_pos.le).trans hch.2⟩
          have hcx := nhas_mul hc_box hx_box
          have hcx2 := nhas_mul hc_box hx2
          have hcx3 := nhas_mul hc_box hx3
          have hh2_pos : NHas (((c_box.scale 105).add (x_box.scale 10)).add ((c_box.mul (x_box.mul x_box)).scale 21))
              (105 * kC p q t + 10 * (kV p q t * u ^ 2) + 21 * (kC p q t * (kV p q t * u ^ 2) ^ 2)) :=
            nhas_add (nhas_add (nhas_scale 105 hc_box) (nhas_scale 10 hx_box)) (nhas_scale 21 hcx2)
          have hh2_neg : NHas (((M1Interval.NBox.mk (15 * M1Interval.unit) (15 * M1Interval.unit)).add
              ((c_box.mul x_box).scale 105)).add ((x_box.mul x_box).add ((c_box.mul ((x_box.mul x_box).mul x_box)))))
              (15 + 105 * (kC p q t * (kV p q t * u ^ 2)) + ((kV p q t * u ^ 2) ^ 2 + kC p q t * (kV p q t * u ^ 2) ^ 3)) :=
            nhas_add (nhas_add (by simp [NHas, U]) (nhas_scale 105 hcx)) (nhas_add hx2 hcx3)
          have hh2_s := shas_subNBox hh2_pos hh2_neg
          have hpref_t : NHas (((M1Interval.NBox.mk r52_h.lo r52_l.hi).mul (c_box.divNat 3)).mul ex)
              (kR p q t ^ (5/2 : ℝ) * (kC p q t / 3) * Real.exp (-(kV p q t * u ^ 2) / 2)) :=
            nhas_mul (nhas_mul hr52_box (nhas_divNat hc_box (by decide))) hex
          have hkt := loContrib_sound (tm := tm) hpref_t hh2_s
          obtain ⟨h2u, h2t⟩ := h2 t u ht1 ht2 hu1 hu2
          constructor
          · dsimp [M1Interval.accumTerm]; push_cast
            have hEq : (termWeight tm * (kR p q t ^ (5/2 : ℝ) * kV p q t * Real.exp (-(kV p q t * u ^ 2) / 2)) *
                (10 * (kV p q t * u ^ 2) / 3 - (5 + (kV p q t * u ^ 2) ^ 2 / 3))) =
                termWeight tm * kR p q t ^ (5/2 : ℝ) * kV p q t *
                  (10 * (kV p q t * u ^ 2) / 3 - (5 + (kV p q t * u ^ 2) ^ 2 / 3)) *
                  Real.exp (-(kV p q t * u ^ 2) / 2) := by ring
            rw [hEq] at hku; linarith
          · dsimp [M1Interval.accumTerm]; push_cast
            have hEq : (termWeight tm * (kR p q t ^ (5/2 : ℝ) * (kC p q t / 3) * Real.exp (-(kV p q t * u ^ 2) / 2)) *
                ((105 * kC p q t + 10 * (kV p q t * u ^ 2) + 21 * (kC p q t * (kV p q t * u ^ 2) ^ 2)) -
                 (15 + 105 * (kC p q t * (kV p q t * u ^ 2)) + ((kV p q t * u ^ 2) ^ 2 + kC p q t * (kV p q t * u ^ 2) ^ 3)))) =
                termWeight tm * kR p q t ^ (5/2 : ℝ) * (kC p q t / 3) *
                  ((105 * kC p q t + 10 * (kV p q t * u ^ 2) + 21 * kC p q t * (kV p q t * u ^ 2) ^ 2) -
                   (15 + 105 * kC p q t * (kV p q t * u ^ 2) + (kV p q t * u ^ 2) ^ 2 + kC p q t * (kV p q t * u ^ 2) ^ 3)) *
                  Real.exp (-(kV p q t * u ^ 2) / 2) := by ring
            rw [hEq] at hkt; linarith)
      simp only [List.foldl_cons, cornerSum, guuSum, gttSum, List.map_cons, List.sum_cons] at hstep ⊢
      refine ⟨?_, ?_, ?_, ?_, fun t u ht1 ht2 hu1 hu2 => ⟨?_, ?_⟩⟩
      · convert hstep.1 using 2; ring
      · convert hstep.2.1 using 2; ring
      · convert hstep.2.2.1 using 2; ring
      · convert hstep.2.2.2.1 using 2; ring
      · convert (hstep.2.2.2.2 t u ht1 ht2 hu1 hu2).1 using 2; ring
      · convert (hstep.2.2.2.2 t u ht1 ht2 hu1 hu2).2 using 2; ring
  simpa [M1Interval.zeroAcc] using hgen M1Interval.zeroAcc 0 0 0 0 (fun _ _ => 0) (fun _ _ => 0)
    (by simp [M1Interval.zeroAcc]) (by simp [M1Interval.zeroAcc]) (by simp [M1Interval.zeroAcc])
    (by simp [M1Interval.zeroAcc]) (fun _ _ _ _ _ _ => by simp [M1Interval.zeroAcc])

private theorem basePtHi_sound {aP aN mP mN cP cN kP kN t_i u_i : ℕ}
    {t3 t6 : M1Interval.NBox}
    (ht3 : NHas t3 (((t_i : ℝ) / U) ^ 3)) (ht6 : NHas t6 (((t_i : ℝ) / U) ^ 6)) :
    let a : ℝ := ((aP : ℝ) - (aN : ℝ)) / U
    let m : ℝ := ((mP : ℝ) - (mN : ℝ)) / U
    let c : ℝ := ((cP : ℝ) - (cN : ℝ)) / U
    let k : ℝ := ((kP : ℝ) - (kN : ℝ)) / U
    let t : ℝ := (t_i : ℝ) / U
    let u : ℝ := (u_i : ℝ) / U
    let b := M1Interval.basePtHi aP aN mP mN cP cN kP kN t_i t3 t6 u_i
    (t ^ 3 * (1 - m1Alpha * u * (1 + t)) - (a + m * u) - t ^ 6 * (c + k * (t * u))) * U ≤
      (b.1 : ℝ) - (b.2 : ℝ) := by
  intro a m c k t u
  have h1t : NHas ⟨M1Interval.unit + t_i, M1Interval.unit + t_i⟩ (1 + t) := by
    simpa [NHas, M1Interval.NBox.add, U, t] using nhas_add (show NHas ⟨M1Interval.unit, M1Interval.unit⟩ 1 by simp [NHas, U]) (nhas_pt t_i)
  have hau : NHas (M1Interval.NBox.mul ⟨M1Interval.certAlpha, M1Interval.certAlpha⟩
      (M1Interval.NBox.mul ⟨u_i, u_i⟩ ⟨M1Interval.unit + t_i, M1Interval.unit + t_i⟩))
      (m1Alpha * (u * (1 + t))) := by
    rw [← m1Alpha_eq]
    exact nhas_mul (nhas_pt M1Interval.certAlpha) (nhas_mul (nhas_pt u_i) h1t)
  have hp1 : SHas (M1Interval.SBox.mulNBoxRaw t3
      (M1Interval.SBox.subNBox ⟨M1Interval.unit, M1Interval.unit⟩ _))
      (t ^ 3 * (1 - m1Alpha * (u * (1 + t)))) :=
    shas_mulNBoxRaw ht3 (shas_subNBox (by simp [NHas, U]) hau)
  have hmu : SHas (M1Interval.SBox.subNBox (M1Interval.NBox.mul ⟨mP, mP⟩ ⟨u_i, u_i⟩)
      (M1Interval.NBox.mul ⟨mN, mN⟩ ⟨u_i, u_i⟩)) (m * u) := by
    have := shas_subNBox (nhas_mul (nhas_pt mP) (nhas_pt u_i)) (nhas_mul (nhas_pt mN) (nhas_pt u_i))
    convert this using 1; dsimp [m]; ring
  have hp2 : SHas (M1Interval.SBox.add ⟨aP, aN, aP, aN⟩ _) (a + m * u) :=
    shas_add (by simp [SHas, a, div_mul_cancel₀ _ U_pos.ne']) hmu
  let tuPt := M1Interval.NBox.mul ⟨t_i, t_i⟩ ⟨u_i, u_i⟩
  have htu : NHas tuPt (t * u) :=
    nhas_mul (nhas_pt t_i) (nhas_pt u_i)
  have hktu : SHas (M1Interval.SBox.subNBox (M1Interval.NBox.mul ⟨kP, kP⟩ tuPt)
      (M1Interval.NBox.mul ⟨kN, kN⟩ tuPt)) (k * (t * u)) := by
    have := shas_subNBox (nhas_mul (nhas_pt kP) htu) (nhas_mul (nhas_pt kN) htu)
    convert this using 1; dsimp [k]; ring
  have hp3 : SHas (M1Interval.SBox.mulNBoxRaw t6 (M1Interval.SBox.add ⟨cP, cN, cP, cN⟩ _))
      (t ^ 6 * (c + k * (t * u))) :=
    shas_mulNBoxRaw ht6 (shas_add (by simp [SHas, c, div_mul_cancel₀ _ U_pos.ne']) hktu)
  have hres := (shas_sub (shas_sub hp1 hp2) hp3).2
  have hEq : t ^ 3 * (1 - m1Alpha * u * (1 + t)) - (a + m * u) - t ^ 6 * (c + k * (t * u)) =
      t ^ 3 * (1 - m1Alpha * (u * (1 + t))) - (a + m * u) - t ^ 6 * (c + k * (t * u)) := by ring
  rw [hEq]
  dsimp only [M1Interval.basePtHi]
  exact hres

private theorem checkBox_sound {tl th ul uh errHint : ℕ}
    (hok : M1Interval.checkBox tl th ul uh errHint = true)
    {t u : ℝ} (ht1 : (tl : ℝ) / U ≤ t) (ht2 : t ≤ (th : ℝ) / U)
    (hu1 : (ul : ℝ) / U ≤ u) (hu2 : u ≤ (uh : ℝ) / U) :
    t ^ 3 * (1 - m1Alpha * u * (1 + t)) + 2 * t ^ 3 * u * gaussMellinGram m1Widths m1GramC 1 t u ≤
      m1Profile u + t ^ 6 * m1Profile (t * u) := by
  unfold M1Interval.checkBox at hok
  split at hok
  · cases hok
  rename_i hvalid
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or] at hvalid
  have htl_pos : 0 < tl := Nat.le_of_ble_eq_true (by
    cases h : Nat.ble 1 tl <;> simp_all)
  have htl_le_th : tl ≤ th := Nat.le_of_ble_eq_true (by
    cases h : Nat.ble tl th <;> simp_all)
  have hul_le_uh : ul ≤ uh := Nat.le_of_ble_eq_true (by
    cases h : Nat.ble ul uh <;> simp_all)
  set tlr : ℝ := (tl : ℝ) / U; set thr : ℝ := (th : ℝ) / U
  set ulr : ℝ := (ul : ℝ) / U; set uhr : ℝ := (uh : ℝ) / U
  have ht_pos : 0 < t := (div_pos (by exact_mod_cast htl_pos) U_pos).trans_le ht1
  have htlr_le : tlr ≤ thr := div_le_div_of_nonneg_right (by exact_mod_cast htl_le_th) U_pos.le
  have hulr_le : ulr ≤ uhr := div_le_div_of_nonneg_right (by exact_mod_cast hul_le_uh) U_pos.le
  -- Unpack the 5 boolean checks from hok
  dsimp only at hok
  set llU := M1Interval.lowerLine ul uh
  set aP := llU.1; set aN := llU.2.1; set mP := llU.2.2.1; set mN := llU.2.2.2
  set tu := M1Interval.NBox.mul ⟨tl, th⟩ ⟨ul, uh⟩
  set llTU := M1Interval.lowerLine tu.lo tu.hi
  set cP := llTU.1; set cN := llTU.2.1; set kP := llTU.2.2.1; set kN := llTU.2.2.2
  set tl2 : M1Interval.NBox := ⟨(tl * tl) / M1Interval.unit, (tl * tl + M1Interval.unitM1) / M1Interval.unit⟩
  set th2 : M1Interval.NBox := ⟨(th * th) / M1Interval.unit, (th * th + M1Interval.unitM1) / M1Interval.unit⟩
  set t2 : M1Interval.NBox := ⟨tl2.lo, th2.hi⟩
  set tl3 := tl2.mul ⟨tl, tl⟩
  set th3 := th2.mul ⟨th, th⟩
  set t4 : M1Interval.NBox := ⟨(tl2.mul tl2).lo, (th2.mul th2).hi⟩
  set t5 : M1Interval.NBox := ⟨(M1Interval.NBox.mul ⟨t4.lo, t4.lo⟩ ⟨tl, tl⟩).lo,
    (M1Interval.NBox.mul ⟨t4.hi, t4.hi⟩ ⟨th, th⟩).hi⟩
  set tl6 := tl3.mul tl3
  set th6 := th3.mul th3
  set t6 : M1Interval.NBox := ⟨tl6.lo, th6.hi⟩
  set ul2 : M1Interval.NBox := ⟨(ul * ul) / M1Interval.unit, (ul * ul + M1Interval.unitM1) / M1Interval.unit⟩
  set uh2 : M1Interval.NBox := ⟨(uh * uh) / M1Interval.unit, (uh * uh + M1Interval.unitM1) / M1Interval.unit⟩
  set acc := M1Interval.certTerms.foldl (M1Interval.accumTerm tl2 th2 ul2 uh2) M1Interval.zeroAcc
  set tBox : M1Interval.NBox := ⟨tl, th⟩
  set uBox : M1Interval.NBox := ⟨ul, uh⟩
  set d2tPos := (tBox.scale 6).add (((t4.scale 30).mul ⟨cN, cN⟩).add ((t5.scale 42).mul (M1Interval.NBox.mul ⟨kN, kN⟩ uBox)))
  set d2tNeg := (M1Interval.NBox.mul ⟨M1Interval.certAlpha, M1Interval.certAlpha⟩
    (uBox.mul ((tBox.scale 6).add (t2.scale 12)))).add
    (((t4.scale 30).mul ⟨cP, cP⟩).add ((t5.scale 42).mul (M1Interval.NBox.mul ⟨kP, kP⟩ uBox)))
  set scDu2Hi := ((t6.mul uBox).scale 2).hi
  set MuuN := (scDu2Hi * (acc.guuN - acc.guuP) + M1Interval.unitM1) / M1Interval.unit
  set scDt2Hi := ((t4.mul uBox).scale 2).hi
  set MttN := (d2tNeg.hi + (scDt2Hi * (acc.gttN - acc.gttP) + M1Interval.unitM1) / M1Interval.unit) - d2tPos.lo
  set duN := uh - ul; set dtN := th - tl
  set du2N := (duN * duN + M1Interval.unitM1) / M1Interval.unit
  set dt2N := (dtN * dtN + M1Interval.unitM1) / M1Interval.unit
  set errN := (MuuN * du2N + 8 * M1Interval.unit - 1) / (8 * M1Interval.unit) +
    (MttN * dt2N + 8 * M1Interval.unit - 1) / (8 * M1Interval.unit)
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨herr_ok, hc00_ok⟩, hc01_ok⟩, hc10_ok⟩, hc11_ok⟩ := hok
  -- Smooth surrogate f(s, v) >= LHS - RHS on [tlr, thr] × [ulr, uhr]
  set a : ℝ := ((aP : ℝ) - (aN : ℝ)) / U
  set m : ℝ := ((mP : ℝ) - (mN : ℝ)) / U
  set c : ℝ := ((cP : ℝ) - (cN : ℝ)) / U
  set k : ℝ := ((kP : ℝ) - (kN : ℝ)) / U
  let f (s v : ℝ) : ℝ :=
    s ^ 3 * (1 - m1Alpha * v * (1 + s)) - (a + m * v) - s ^ 6 * (c + k * (s * v)) +
      2 * (M1Interval.certTerms.map fun tm => termWeight tm * termKernel (tm.p : ℝ) (tm.q : ℝ) s v).sum
  -- First show LHS - RHS ≤ f t u using lowerLine_le
  have hll_u : a + m * u ≤ m1Profile u := lowerLine_le hul_le_uh hu1 hu2
  have htu_in : NHas tu (t * u) := nhas_mul ⟨(div_le_iff₀ U_pos).1 ht1, (le_div_iff₀ U_pos).1 ht2⟩
    ⟨(div_le_iff₀ U_pos).1 hu1, (le_div_iff₀ U_pos).1 hu2⟩
  have htu_le : tu.lo ≤ tu.hi := by
    have : (tu.lo : ℝ) ≤ (tu.hi : ℝ) := htu_in.1.trans htu_in.2
    exact_mod_cast this
  have hll_tu : c + k * (t * u) ≤ m1Profile (t * u) :=
    lowerLine_le htu_le ((div_le_iff₀ U_pos).2 htu_in.1) ((le_div_iff₀ U_pos).2 htu_in.2)
  have hkern_eq : 2 * t ^ 3 * u * gaussMellinGram m1Widths m1GramC 1 t u =
      2 * (M1Interval.certTerms.map fun tm => termWeight tm * termKernel (tm.p : ℝ) (tm.q : ℝ) t u).sum := by
    rw [gaussMellinGram_eq_terms, list_mul_sum, list_mul_sum]
    rw [List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro tm htm
    have htm_pos : 0 < tm.p ∧ 0 < tm.q := by
      have : ∀ x ∈ M1Interval.certTerms, 0 < x.p ∧ 0 < x.q := by decide
      exact this tm htm
    have hk := gaussMellinKernel_eq_termKernel (p := (tm.p : ℝ)) (q := (tm.q : ℝ)) (t := t) (u := u)
      (by exact_mod_cast htm_pos.1) (by exact_mod_cast htm_pos.2) ht_pos
    dsimp [Function.comp]
    linear_combination termWeight tm * hk
  suffices hf_le : f t u ≤ 0 by
    dsimp [f] at hf_le
    rw [hkern_eq]
    have ht6_nn : 0 ≤ t ^ 6 := pow_nonneg ht_pos.le 6
    have hmul := mul_le_mul_of_nonneg_left hll_tu ht6_nn
    linarith [hf_le, hll_u, hmul]
  -- Enclosures of powers of t and u
  have htl2 : NHas tl2 (tlr ^ 2) := by rw [sq]; have hprod := nhas_mul (nhas_pt tl) (nhas_pt tl); exact hprod
  have hth2 : NHas th2 (thr ^ 2) := by rw [sq]; have hprod := nhas_mul (nhas_pt th) (nhas_pt th); exact hprod
  have hul2 : NHas ul2 (ulr ^ 2) := by rw [sq]; have hprod := nhas_mul (nhas_pt ul) (nhas_pt ul); exact hprod
  have huh2 : NHas uh2 (uhr ^ 2) := by rw [sq]; have hprod := nhas_mul (nhas_pt uh) (nhas_pt uh); exact hprod
  have htl3 : NHas tl3 (tlr ^ 3) := by rw [pow_succ]; exact nhas_mul htl2 (nhas_pt tl)
  have hth3 : NHas th3 (thr ^ 3) := by rw [pow_succ]; exact nhas_mul hth2 (nhas_pt th)
  have htl6 : NHas tl6 (tlr ^ 6) := by rw [show (6 : ℕ) = 3 + 3 by rfl, pow_add]; exact nhas_mul htl3 htl3
  have hth6 : NHas th6 (thr ^ 6) := by rw [show (6 : ℕ) = 3 + 3 by rfl, pow_add]; exact nhas_mul hth3 hth3
  have htl4 : NHas (tl2.mul tl2) (tlr ^ 4) := by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; exact nhas_mul htl2 htl2
  have hth4 : NHas (th2.mul th2) (thr ^ 4) := by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; exact nhas_mul hth2 hth2
  have hterms_ge1 : ∀ tm ∈ M1Interval.certTerms, 1 ≤ tm.p ∧ 1 ≤ tm.q := by decide
  have hacc := accum_foldl_sound M1Interval.certTerms hterms_ge1 htl_pos htl_le_th hul_le_uh htl2 hth2 hul2 huh2
  -- Derivatives of f for bilinear_upper_bound
  let fu (s v : ℝ) : ℝ :=
    -m1Alpha * s ^ 3 * (1 + s) - m - k * s ^ 7 +
      2 * (M1Interval.certTerms.map fun tm =>
        termWeight tm * (s ^ 6 * kR (tm.p : ℝ) (tm.q : ℝ) s ^ (5/2 : ℝ) *
          (1 - 2 * (kV (tm.p : ℝ) (tm.q : ℝ) s * v ^ 2) + (kV (tm.p : ℝ) (tm.q : ℝ) s * v ^ 2) ^ 2 / 3) *
          Real.exp (-(kV (tm.p : ℝ) (tm.q : ℝ) s * v ^ 2) / 2))).sum
  let fuu (s v : ℝ) : ℝ := 2 * (s ^ 6 * v) * guuSum M1Interval.certTerms s v
  let ft (s v : ℝ) : ℝ :=
    3 * s ^ 2 - m1Alpha * v * (3 * s ^ 2 + 4 * s ^ 3) - 6 * c * s ^ 5 - 7 * k * v * s ^ 6 +
      2 * (M1Interval.certTerms.map fun tm => termWeight tm * termDeriv1T (tm.p : ℝ) (tm.q : ℝ) s v).sum
  let ftt (s v : ℝ) : ℝ :=
    (6 * s - m1Alpha * v * (6 * s + 12 * s ^ 2) - 30 * c * s ^ 4 - 42 * k * v * s ^ 5) +
      2 * (s ^ 4 * v) * gttSum M1Interval.certTerms s v
  -- Helper for HasDerivAt of List.sum
  have hasDerivAt_list_sum : ∀ {α : Type} (l : List α) (F F' : α → ℝ → ℝ) (z : ℝ),
      (∀ x ∈ l, HasDerivAt (F x) (F' x z) z) →
      HasDerivAt (fun w => (l.map fun x => F x w).sum) ((l.map fun x => F' x z).sum) z := by
    intro α l F F' z hd
    induction l with
    | nil => simpa using hasDerivAt_const z (0 : ℝ)
    | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hd x (by simp)).add (ih fun y hy => hd y (by simp [hy]))
  -- Verify derivatives
  have hdu1 : ∀ s ∈ Set.Icc tlr thr, ∀ v ∈ Set.Icc ulr uhr, HasDerivAt (f s) (fu s v) v := by
    intro s _ v _
    have hbase : HasDerivAt (fun z => s ^ 3 * (1 - m1Alpha * z * (1 + s)) - (a + m * z) - s ^ 6 * (c + k * (s * z)))
        (-m1Alpha * s ^ 3 * (1 + s) - m - k * s ^ 7) v := by
      have d1 := ((hasDerivAt_const v (1:ℝ)).sub (((hasDerivAt_id' v).const_mul m1Alpha).mul_const (1 + s))).const_mul (s ^ 3)
      have d2 := (hasDerivAt_const v a).add ((hasDerivAt_id' v).const_mul m)
      have d3 := ((hasDerivAt_const v c).add (((hasDerivAt_id' v).const_mul s).const_mul k)).const_mul (s ^ 6)
      rw [show -m1Alpha * s ^ 3 * (1 + s) - m - k * s ^ 7 =
          s ^ 3 * (0 - m1Alpha * 1 * (1 + s)) - (0 + m * 1) - s ^ 6 * (0 + k * (s * 1)) by ring]
      exact (d1.sub d2).sub d3
    have hsum := hasDerivAt_list_sum M1Interval.certTerms
      (fun tm z => termWeight tm * termKernel (tm.p : ℝ) (tm.q : ℝ) s z)
      (fun tm z => termWeight tm * (s ^ 6 * kR (tm.p : ℝ) (tm.q : ℝ) s ^ (5/2 : ℝ) *
        (1 - 2 * (kV (tm.p : ℝ) (tm.q : ℝ) s * z ^ 2) + (kV (tm.p : ℝ) (tm.q : ℝ) s * z ^ 2) ^ 2 / 3) *
        Real.exp (-(kV (tm.p : ℝ) (tm.q : ℝ) s * z ^ 2) / 2))) v
      (fun tm _ => (termKernel_deriv_u (tm.p : ℝ) (tm.q : ℝ) s v).1.const_mul (termWeight tm))
    exact hbase.add (hsum.const_mul 2)
  have hdu2 : ∀ s ∈ Set.Icc tlr thr, ∀ v ∈ Set.Icc ulr uhr, HasDerivAt (fu s) (fuu s v) v := by
    intro s _ v _
    have hsum := hasDerivAt_list_sum M1Interval.certTerms
      (fun tm z => termWeight tm * (s ^ 6 * kR (tm.p : ℝ) (tm.q : ℝ) s ^ (5/2 : ℝ) *
        (1 - 2 * (kV (tm.p : ℝ) (tm.q : ℝ) s * z ^ 2) + (kV (tm.p : ℝ) (tm.q : ℝ) s * z ^ 2) ^ 2 / 3) *
        Real.exp (-(kV (tm.p : ℝ) (tm.q : ℝ) s * z ^ 2) / 2)))
      (fun tm z => termWeight tm * (s ^ 6 * z * kR (tm.p : ℝ) (tm.q : ℝ) s ^ (5/2 : ℝ) *
        kV (tm.p : ℝ) (tm.q : ℝ) s * (10 * (kV (tm.p : ℝ) (tm.q : ℝ) s * z ^ 2) / 3 -
        (5 + (kV (tm.p : ℝ) (tm.q : ℝ) s * z ^ 2) ^ 2 / 3)) * Real.exp (-(kV (tm.p : ℝ) (tm.q : ℝ) s * z ^ 2) / 2))) v
      (fun tm _ => (termKernel_deriv_u (tm.p : ℝ) (tm.q : ℝ) s v).2.const_mul (termWeight tm))
    convert (hasDerivAt_const v (-m1Alpha * s ^ 3 * (1 + s) - m - k * s ^ 7)).add (hsum.const_mul 2) using 1
    dsimp [fuu, guuSum]
    rw [zero_add, list_mul_sum, list_mul_sum, List.map_map, List.map_map]
    congr 1; apply List.map_congr_left; intro tm _; dsimp [Function.comp]; ring
  have hdt1 : ∀ v ∈ Set.Icc ulr uhr, ∀ s ∈ Set.Icc tlr thr, HasDerivAt (fun w => f w v) (ft s v) s := by
    intro v _ s hs
    have hs_pos : 0 < s := (div_pos (by exact_mod_cast htl_pos) U_pos).trans_le hs.1
    have hbase : HasDerivAt (fun w => w ^ 3 * (1 - m1Alpha * v * (1 + w)) - (a + m * v) - w ^ 6 * (c + k * (w * v)))
        (3 * s ^ 2 - m1Alpha * v * (3 * s ^ 2 + 4 * s ^ 3) - 6 * c * s ^ 5 - 7 * k * v * s ^ 6) s := by
      have d1 := (hasDerivAt_pow 3 s).mul ((hasDerivAt_const s (1:ℝ)).sub (((hasDerivAt_const s (1:ℝ)).add (hasDerivAt_id' s)).const_mul (m1Alpha * v)))
      have d3 := (hasDerivAt_pow 6 s).mul ((hasDerivAt_const s c).add (((hasDerivAt_id' s).mul_const v).const_mul k))
      rw [show 3 * s ^ 2 - m1Alpha * v * (3 * s ^ 2 + 4 * s ^ 3) - 6 * c * s ^ 5 - 7 * k * v * s ^ 6 =
          (3 * s ^ (3 - 1) * (1 - m1Alpha * v * (1 + s)) + s ^ 3 * (0 - m1Alpha * v * (0 + 1))) - 0 -
          (6 * s ^ (6 - 1) * (c + k * (s * v)) + s ^ 6 * (0 + k * (1 * v))) by ring]
      exact (d1.sub (hasDerivAt_const s (a + m * v))).sub d3
    have hsum := hasDerivAt_list_sum M1Interval.certTerms
      (fun tm w => termWeight tm * termKernel (tm.p : ℝ) (tm.q : ℝ) w v)
      (fun tm w => termWeight tm * termDeriv1T (tm.p : ℝ) (tm.q : ℝ) w v) s
      (fun tm htm => (termKernel_deriv_t (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hterms_ge1 tm htm).1)
        (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hterms_ge1 tm htm).2) hs_pos).1.const_mul _)
    exact hbase.add (hsum.const_mul 2)
  have hdt2 : ∀ v ∈ Set.Icc ulr uhr, ∀ s ∈ Set.Icc tlr thr, HasDerivAt (fun w => ft w v) (ftt s v) s := by
    intro v _ s hs
    have hs_pos : 0 < s := (div_pos (by exact_mod_cast htl_pos) U_pos).trans_le hs.1
    have hbase : HasDerivAt (fun w => 3 * w ^ 2 - m1Alpha * v * (3 * w ^ 2 + 4 * w ^ 3) - 6 * c * w ^ 5 - 7 * k * v * w ^ 6)
        (6 * s - m1Alpha * v * (6 * s + 12 * s ^ 2) - 30 * c * s ^ 4 - 42 * k * v * s ^ 5) s := by
      have d1 := (hasDerivAt_pow 2 s).const_mul 3
      have d2 := (((hasDerivAt_pow 2 s).const_mul 3).add ((hasDerivAt_pow 3 s).const_mul 4)).const_mul (m1Alpha * v)
      have d3 := (hasDerivAt_pow 5 s).const_mul (6 * c)
      have d4 := (hasDerivAt_pow 6 s).const_mul (7 * k * v)
      convert ((d1.sub d2).sub d3).sub d4 using 1; ring
    have hsum := hasDerivAt_list_sum M1Interval.certTerms
      (fun tm w => termWeight tm * termDeriv1T (tm.p : ℝ) (tm.q : ℝ) w v)
      (fun tm w => termWeight tm * termDeriv2T (tm.p : ℝ) (tm.q : ℝ) w v) s
      (fun tm htm => (termKernel_deriv_t (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hterms_ge1 tm htm).1)
        (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hterms_ge1 tm htm).2) hs_pos).2.const_mul _)
    convert hbase.add (hsum.const_mul 2) using 1
    dsimp [ftt, gttSum, termDeriv2T]
    congr 1
    rw [list_mul_sum, list_mul_sum, List.map_map, List.map_map]
    congr 1; apply List.map_congr_left; intro tm _; dsimp [Function.comp]; ring
  -- Lower bounds on fuu and ftt
  set Muu : ℝ := (MuuN : ℝ) / U
  set Mtt : ℝ := (MttN : ℝ) / U
  have hbox_pows : ∀ s ∈ Set.Icc tlr thr, ∀ v ∈ Set.Icc ulr uhr,
      NHas tBox s ∧ NHas uBox v ∧ NHas t2 (s ^ 2) ∧ NHas t4 (s ^ 4) ∧ NHas t5 (s ^ 5) ∧ NHas t6 (s ^ 6) := by
    intro s hs v hv
    have hs0 : 0 ≤ s := (div_nonneg (Nat.cast_nonneg _) U_pos.le).trans hs.1
    have ht_b : NHas tBox s := ⟨(div_le_iff₀ U_pos).1 hs.1, (le_div_iff₀ U_pos).1 hs.2⟩
    have hu_b : NHas uBox v := ⟨(div_le_iff₀ U_pos).1 hv.1, (le_div_iff₀ U_pos).1 hv.2⟩
    have ht2_b : NHas t2 (s ^ 2) :=
      ⟨htl2.1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) U_pos.le) hs.1 2) U_pos.le),
       (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs0 hs.2 2) U_pos.le).trans hth2.2⟩
    have ht4_b : NHas t4 (s ^ 4) :=
      ⟨htl4.1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) U_pos.le) hs.1 4) U_pos.le),
       (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs0 hs.2 4) U_pos.le).trans hth4.2⟩
    have ht5_b : NHas t5 (s ^ 5) := by
      have h5l := nhas_mul (show NHas ⟨t4.lo, t4.lo⟩ ((t4.lo : ℝ) / U) from nhas_pt t4.lo) (nhas_pt tl)
      have h5h := nhas_mul (show NHas ⟨t4.hi, t4.hi⟩ ((t4.hi : ℝ) / U) from nhas_pt t4.hi) (nhas_pt th)
      have h4lo : (t4.lo : ℝ) / U ≤ s ^ 4 := (div_le_iff₀ U_pos).2 ht4_b.1
      have h4hi : s ^ 4 ≤ (t4.hi : ℝ) / U := (le_div_iff₀ U_pos).2 ht4_b.2
      constructor
      · refine h5l.1.trans (mul_le_mul_of_nonneg_right ?_ U_pos.le)
        rw [pow_succ]
        exact mul_le_mul h4lo hs.1 (div_nonneg (Nat.cast_nonneg _) U_pos.le) (pow_nonneg hs0 4)
      · refine (mul_le_mul_of_nonneg_right ?_ U_pos.le).trans h5h.2
        rw [pow_succ]
        exact mul_le_mul h4hi hs.2 hs0 (div_nonneg (Nat.cast_nonneg _) U_pos.le)
    have ht6_b : NHas t6 (s ^ 6) :=
      ⟨htl6.1.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) U_pos.le) hs.1 6) U_pos.le),
       (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs0 hs.2 6) U_pos.le).trans hth6.2⟩
    exact ⟨ht_b, hu_b, ht2_b, ht4_b, ht5_b, ht6_b⟩
  have hlowU : ∀ s ∈ Set.Icc tlr thr, ∀ v ∈ Set.Icc ulr uhr, -Muu ≤ fuu s v := by
    intro s hs v hv
    obtain ⟨_, hu_b, _, _, _, ht6_b⟩ := hbox_pows s hs v hv
    have hsc := nhas_scale 2 (nhas_mul ht6_b hu_b)
    have hguu := (hacc.2.2.2.2 s v hs.1 hs.2 hv.1 hv.2).1
    have hneg : -(guuSum M1Interval.certTerms s v * U) ≤ ((acc.guuN - acc.guuP : ℕ) : ℝ) :=
      (by linarith : _ ≤ (acc.guuN : ℝ) - (acc.guuP : ℝ)).trans (nat_sub_ge acc.guuN acc.guuP)
    have hsc_nn : 0 ≤ 2 * (s ^ 6 * v) := nhas_nonneg hsc
    have hprod : -(fuu s v * U) ≤ (scDu2Hi : ℝ) / U * ((acc.guuN - acc.guuP : ℕ) : ℝ) := by
      dsimp [fuu]
      have h1 : -(2 * (s ^ 6 * v) * guuSum M1Interval.certTerms s v * U) =
          (2 * (s ^ 6 * v)) * (-(guuSum M1Interval.certTerms s v * U)) := by ring
      rw [h1]
      exact (mul_le_mul_of_nonneg_left hneg hsc_nn).trans
        (mul_le_mul_of_nonneg_right ((le_div_iff₀ U_pos).2 hsc.2) (Nat.cast_nonneg _))
    have hc := nat_div_ceil (scDu2Hi * (acc.guuN - acc.guuP)) M1Interval.unit unit_pos
    have hm : scDu2Hi * (acc.guuN - acc.guuP) + M1Interval.unitM1 =
        scDu2Hi * (acc.guuN - acc.guuP) + M1Interval.unit - 1 := by unfold M1Interval.unit M1Interval.unitM1; omega
    have hMuu_ge : (scDu2Hi : ℝ) / U * ((acc.guuN - acc.guuP : ℕ) : ℝ) ≤ (MuuN : ℝ) := by
      dsimp [MuuN]; rw [hm]
      rw [div_mul_eq_mul_div, div_le_iff₀ U_pos]
      simpa [U] using hc
    have : -Muu * U ≤ fuu s v * U := by dsimp [Muu]; rw [neg_mul, div_mul_cancel₀ _ U_pos.ne']; linarith
    exact le_of_mul_le_mul_right this U_pos
  have hlowT : ∀ v ∈ Set.Icc ulr uhr, ∀ s ∈ Set.Icc tlr thr, -Mtt ≤ ftt s v := by
    intro v hv s hs
    obtain ⟨ht_b, hu_b, ht2_b, ht4_b, ht5_b, _⟩ := hbox_pows s hs v hv
    have hd2Pos : NHas d2tPos
        (6 * s + (30 * s ^ 4 * ((cN : ℝ) / U) + 42 * s ^ 5 * (((kN : ℝ) / U) * v))) :=
      nhas_add (nhas_scale 6 ht_b)
        (nhas_add (nhas_mul (nhas_scale 30 ht4_b) (nhas_pt cN))
          (nhas_mul (nhas_scale 42 ht5_b) (nhas_mul (nhas_pt kN) hu_b)))
    have hd2Neg : NHas d2tNeg
        (m1Alpha * (v * (6 * s + 12 * s ^ 2)) +
          (30 * s ^ 4 * ((cP : ℝ) / U) + 42 * s ^ 5 * (((kP : ℝ) / U) * v))) := by
      rw [← m1Alpha_eq]
      exact nhas_add
        (nhas_mul (nhas_pt M1Interval.certAlpha) (nhas_mul hu_b (nhas_add (nhas_scale 6 ht_b) (nhas_scale 12 ht2_b))))
        (nhas_add (nhas_mul (nhas_scale 30 ht4_b) (nhas_pt cP))
          (nhas_mul (nhas_scale 42 ht5_b) (nhas_mul (nhas_pt kP) hu_b)))
    have hbase_eq : 6 * s - m1Alpha * v * (6 * s + 12 * s ^ 2) - 30 * c * s ^ 4 - 42 * k * v * s ^ 5 =
        (6 * s + (30 * s ^ 4 * ((cN : ℝ) / U) + 42 * s ^ 5 * (((kN : ℝ) / U) * v))) -
        (m1Alpha * (v * (6 * s + 12 * s ^ 2)) +
          (30 * s ^ 4 * ((cP : ℝ) / U) + 42 * s ^ 5 * (((kP : ℝ) / U) * v))) := by
      dsimp [c, k]; ring
    have hsc := nhas_scale 2 (nhas_mul ht4_b hu_b)
    have hgtt := (hacc.2.2.2.2 s v hs.1 hs.2 hv.1 hv.2).2
    have hneg : -(gttSum M1Interval.certTerms s v * U) ≤ ((acc.gttN - acc.gttP : ℕ) : ℝ) :=
      (by linarith : _ ≤ (acc.gttN : ℝ) - (acc.gttP : ℝ)).trans (nat_sub_ge acc.gttN acc.gttP)
    have hprod : -(2 * (s ^ 4 * v) * gttSum M1Interval.certTerms s v * U) ≤
        (scDt2Hi : ℝ) / U * ((acc.gttN - acc.gttP : ℕ) : ℝ) := by
      have h1 : -(2 * (s ^ 4 * v) * gttSum M1Interval.certTerms s v * U) =
          (2 * (s ^ 4 * v)) * (-(gttSum M1Interval.certTerms s v * U)) := by ring
      rw [h1]
      exact (mul_le_mul_of_nonneg_left hneg (nhas_nonneg hsc)).trans
        (mul_le_mul_of_nonneg_right ((le_div_iff₀ U_pos).2 hsc.2) (Nat.cast_nonneg _))
    have hc := nat_div_ceil (scDt2Hi * (acc.gttN - acc.gttP)) M1Interval.unit unit_pos
    have hm : scDt2Hi * (acc.gttN - acc.gttP) + M1Interval.unitM1 =
        scDt2Hi * (acc.gttN - acc.gttP) + M1Interval.unit - 1 := by unfold M1Interval.unit M1Interval.unitM1; omega
    have hgt_bound : (scDt2Hi : ℝ) / U * ((acc.gttN - acc.gttP : ℕ) : ℝ) ≤
        (((scDt2Hi * (acc.gttN - acc.gttP) + M1Interval.unitM1) / M1Interval.unit : ℕ) : ℝ) := by
      rw [hm, div_mul_eq_mul_div, div_le_iff₀ U_pos]; simpa [U] using hc
    have hMtt_ge : (d2tNeg.hi : ℝ) + (((scDt2Hi * (acc.gttN - acc.gttP) + M1Interval.unitM1) / M1Interval.unit : ℕ) : ℝ) -
        (d2tPos.lo : ℝ) ≤ (MttN : ℝ) := by
      simpa [MttN] using nat_sub_ge (d2tNeg.hi + (scDt2Hi * (acc.gttN - acc.gttP) + M1Interval.unitM1) / M1Interval.unit) d2tPos.lo
    have hfin : -(ftt s v * U) ≤ (MttN : ℝ) := by
      dsimp [ftt]; rw [hbase_eq]
      have hsub : -(((6 * s + (30 * s ^ 4 * ((cN : ℝ) / U) + 42 * s ^ 5 * (((kN : ℝ) / U) * v))) -
          (m1Alpha * (v * (6 * s + 12 * s ^ 2)) +
            (30 * s ^ 4 * ((cP : ℝ) / U) + 42 * s ^ 5 * (((kP : ℝ) / U) * v))) +
          2 * (s ^ 4 * v) * gttSum M1Interval.certTerms s v) * U) =
          (m1Alpha * (v * (6 * s + 12 * s ^ 2)) +
            (30 * s ^ 4 * ((cP : ℝ) / U) + 42 * s ^ 5 * (((kP : ℝ) / U) * v))) * U -
          (6 * s + (30 * s ^ 4 * ((cN : ℝ) / U) + 42 * s ^ 5 * (((kN : ℝ) / U) * v))) * U +
          (-(2 * (s ^ 4 * v) * gttSum M1Interval.certTerms s v * U)) := by ring
      rw [hsub]
      linarith [hd2Pos.1, hd2Neg.2, hprod, hgt_bound, hMtt_ge]
    have : -Mtt * U ≤ ftt s v * U := by dsimp [Mtt]; rw [neg_mul, div_mul_cancel₀ _ U_pos.ne']; linarith
    exact le_of_mul_le_mul_right this U_pos
  -- Bound the error term by errHint / U
  have herr_bound : Muu * (uhr - ulr) ^ 2 / 8 + Mtt * (thr - tlr) ^ 2 / 8 ≤ (errHint : ℝ) / U := by
    have hdu_eq : uhr - ulr = (duN : ℝ) / U := by
      dsimp [uhr, ulr, duN]; rw [Nat.cast_sub hul_le_uh]; ring
    have hdt_eq : thr - tlr = (dtN : ℝ) / U := by
      dsimp [thr, tlr, dtN]; rw [Nat.cast_sub htl_le_th]; ring
    have hdu2 : (uhr - ulr) ^ 2 ≤ (du2N : ℝ) / U := by
      rw [hdu_eq, sq]; exact nat_mul_div_unit_ceil duN duN
    have hdt2 : (thr - tlr) ^ 2 ≤ (dt2N : ℝ) / U := by
      rw [hdt_eq, sq]; exact nat_mul_div_unit_ceil dtN dtN
    have heu : Muu * (uhr - ulr) ^ 2 / 8 ≤ (((MuuN * du2N + 8 * M1Interval.unit - 1) / (8 * M1Interval.unit) : ℕ) : ℝ) / U := by
      have h1 : Muu * (uhr - ulr) ^ 2 / 8 ≤ (MuuN : ℝ) / U * ((du2N : ℝ) / U) / 8 := by gcongr
      exact h1.trans (by simpa using nat_mul_div_c_unit_ceil MuuN du2N 8 (by decide))
    have het : Mtt * (thr - tlr) ^ 2 / 8 ≤ (((MttN * dt2N + 8 * M1Interval.unit - 1) / (8 * M1Interval.unit) : ℕ) : ℝ) / U := by
      have h1 : Mtt * (thr - tlr) ^ 2 / 8 ≤ (MttN : ℝ) / U * ((dt2N : ℝ) / U) / 8 := by gcongr
      exact h1.trans (by simpa using nat_mul_div_c_unit_ceil MttN dt2N 8 (by decide))
    have herr_le : (errN : ℝ) ≤ (errHint : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true herr_ok
    have hsum : (((MuuN * du2N + 8 * M1Interval.unit - 1) / (8 * M1Interval.unit) : ℕ) : ℝ) / U +
        (((MttN * dt2N + 8 * M1Interval.unit - 1) / (8 * M1Interval.unit) : ℕ) : ℝ) / U = (errN : ℝ) / U := by
      dsimp [errN]; push_cast; ring
    linarith [heu, het, div_le_div_of_nonneg_right herr_le U_pos.le]
  -- Helper: checkCorner implies f(t_i/U, u_i/U) + errHint/U ≤ 0
  have hcorner : ∀ {t_i u_i gP gN : ℕ} {t3 t6_pt : M1Interval.NBox},
      NHas t3 (((t_i : ℝ) / U) ^ 3) → NHas t6_pt (((t_i : ℝ) / U) ^ 6) →
      cornerSum M1Interval.certTerms ((t_i : ℝ) / U) ((u_i : ℝ) / U) * U ≤ (gP : ℝ) - (gN : ℝ) →
      M1Interval.checkCorner (M1Interval.basePtHi aP aN mP mN cP cN kP kN t_i t3 t6_pt u_i)
        t6_pt u_i gP gN errHint = true →
      f ((t_i : ℝ) / U) ((u_i : ℝ) / U) + (Muu * (uhr - ulr) ^ 2 / 8 + Mtt * (thr - tlr) ^ 2 / 8) ≤ 0 := by
    intro t_i u_i gP gN t3 t6_pt ht3_c ht6_c hgc hchk
    unfold M1Interval.checkCorner at hchk
    dsimp only at hchk
    set sc := (t6_pt.mul ⟨u_i, u_i⟩).scale 2
    have hsc : NHas sc (2 * (((t_i : ℝ) / U) ^ 6 * ((u_i : ℝ) / U))) :=
      nhas_scale 2 (nhas_mul ht6_c (nhas_pt u_i))
    have hb := basePtHi_sound (aP := aP) (aN := aN) (mP := mP) (mN := mN)
      (cP := cP) (cN := cN) (kP := kP) (kN := kN) (u_i := u_i) ht3_c ht6_c
    have hchk_nat := Nat.le_of_ble_eq_true hchk
    have hchk_r : ((M1Interval.basePtHi aP aN mP mN cP cN kP kN t_i t3 t6_pt u_i).1 : ℝ) +
        (((sc.hi * gP + M1Interval.unitM1) / M1Interval.unit : ℕ) : ℝ) + (errHint : ℝ) ≤
        ((M1Interval.basePtHi aP aN mP mN cP cN kP kN t_i t3 t6_pt u_i).2 : ℝ) +
        (((sc.lo * gN / M1Interval.unit : ℕ) : ℝ)) := by exact_mod_cast hchk_nat
    have hterm_eq : 2 * (M1Interval.certTerms.map fun tm =>
        termWeight tm * termKernel (tm.p : ℝ) (tm.q : ℝ) ((t_i : ℝ) / U) ((u_i : ℝ) / U)).sum =
        (2 * (((t_i : ℝ) / U) ^ 6 * ((u_i : ℝ) / U))) *
          cornerSum M1Interval.certTerms ((t_i : ℝ) / U) ((u_i : ℝ) / U) := by
      unfold cornerSum termKernel
      rw [list_mul_sum, list_mul_sum, List.map_map, List.map_map]
      congr 1; apply List.map_congr_left; intro tm _; dsimp [Function.comp]; ring
    have hsc_mul : (2 * (((t_i : ℝ) / U) ^ 6 * ((u_i : ℝ) / U)) *
        cornerSum M1Interval.certTerms ((t_i : ℝ) / U) ((u_i : ℝ) / U)) * U ≤
        (((sc.hi * gP + M1Interval.unitM1) / M1Interval.unit : ℕ) : ℝ) -
        ((sc.lo * gN / M1Interval.unit : ℕ) : ℝ) := by
      have hsc_nn : 0 ≤ 2 * (((t_i : ℝ) / U) ^ 6 * ((u_i : ℝ) / U)) := nhas_nonneg hsc
      have h1 : (2 * (((t_i : ℝ) / U) ^ 6 * ((u_i : ℝ) / U)) * U) *
          (cornerSum M1Interval.certTerms ((t_i : ℝ) / U) ((u_i : ℝ) / U) * U) ≤
          (2 * (((t_i : ℝ) / U) ^ 6 * ((u_i : ℝ) / U)) * U) * ((gP : ℝ) - (gN : ℝ)) :=
        mul_le_mul_of_nonneg_left hgc (mul_nonneg hsc_nn U_pos.le)
      have hp_le : (2 * (((t_i : ℝ) / U) ^ 6 * ((u_i : ℝ) / U)) * U) * (gP : ℝ) ≤
          (sc.hi : ℝ) * (gP : ℝ) := mul_le_mul_of_nonneg_right hsc.2 (Nat.cast_nonneg _)
      have hn_ge : (sc.lo : ℝ) * (gN : ℝ) ≤
          (2 * (((t_i : ℝ) / U) ^ 6 * ((u_i : ℝ) / U)) * U) * (gN : ℝ) :=
        mul_le_mul_of_nonneg_right hsc.1 (Nat.cast_nonneg _)
      have hceil : (sc.hi : ℝ) * (gP : ℝ) ≤ (((sc.hi * gP + M1Interval.unitM1) / M1Interval.unit : ℕ) : ℝ) * U := by
        have hm : sc.hi * gP + M1Interval.unitM1 = sc.hi * gP + M1Interval.unit - 1 := by
          unfold M1Interval.unit M1Interval.unitM1; omega
        rw [hm]; simpa [U] using nat_div_ceil (sc.hi * gP) M1Interval.unit unit_pos
      have hfloor : ((sc.lo * gN / M1Interval.unit : ℕ) : ℝ) * U ≤ (sc.lo : ℝ) * (gN : ℝ) := by
        simpa [U] using nat_div_floor (sc.lo * gN) M1Interval.unit
      have hEq : (2 * (((t_i : ℝ) / U) ^ 6 * ((u_i : ℝ) / U)) *
          cornerSum M1Interval.certTerms ((t_i : ℝ) / U) ((u_i : ℝ) / U)) * U * U =
          (2 * (((t_i : ℝ) / U) ^ 6 * ((u_i : ℝ) / U)) * U) *
          (cornerSum M1Interval.certTerms ((t_i : ℝ) / U) ((u_i : ℝ) / U) * U) := by ring
      apply le_of_mul_le_mul_right _ U_pos
      linarith [hEq, h1, hp_le, hn_ge, hceil, hfloor]
    have hfu : f ((t_i : ℝ) / U) ((u_i : ℝ) / U) * U + (errHint : ℝ) ≤ 0 := by
      dsimp [f]; rw [hterm_eq]; linarith [hb, hsc_mul, hchk_r]
    have herrU : (Muu * (uhr - ulr) ^ 2 / 8 + Mtt * (thr - tlr) ^ 2 / 8) * U ≤ (errHint : ℝ) :=
      (le_div_iff₀ U_pos).1 herr_bound
    exact nonpos_of_mul_nonpos_left (by linarith) U_pos
  exact bilinear_upper_bound htlr_le hulr_le (div_nonneg (Nat.cast_nonneg _) U_pos.le)
    (div_nonneg (Nat.cast_nonneg _) U_pos.le) hdu1 hdu2 hlowU hdt1 hdt2 hlowT
    (hcorner htl3 htl6 hacc.1 hc00_ok)
    (hcorner htl3 htl6 hacc.2.1 hc01_ok)
    (hcorner hth3 hth6 hacc.2.2.1 hc10_ok)
    (hcorner hth3 hth6 hacc.2.2.2.1 hc11_ok)
    ⟨ht1, ht2⟩ ⟨hu1, hu2⟩

private theorem checkTree_sound (tr : M1Interval.Tree) :
    ∀ {tl th ul uh : ℕ}, M1Interval.checkTree tl th ul uh tr = true →
    ∀ {t u : ℝ}, (tl : ℝ) / U ≤ t → t ≤ (th : ℝ) / U → (ul : ℝ) / U ≤ u → u ≤ (uh : ℝ) / U →
    t ^ 3 * (1 - m1Alpha * u * (1 + t)) + 2 * t ^ 3 * u * gaussMellinGram m1Widths m1GramC 1 t u ≤
      m1Profile u + t ^ 6 * m1Profile (t * u) := by
  induction tr with
  | leaf errHint =>
    intro tl th ul uh hok t u ht1 ht2 hu1 hu2
    exact checkBox_sound hok ht1 ht2 hu1 hu2
  | splitT l r ihl ihr =>
    intro tl th ul uh hok t u ht1 ht2 hu1 hu2
    simp only [M1Interval.checkTree, Bool.and_eq_true] at hok
    obtain ⟨⟨_, hl⟩, hr⟩ := hok
    rcases le_total t ((((tl + th) / 2 : ℕ) : ℝ) / U) with h | h
    · exact ihl hl ht1 h hu1 hu2
    · exact ihr hr h ht2 hu1 hu2
  | splitU l r ihl ihr =>
    intro tl th ul uh hok t u ht1 ht2 hu1 hu2
    simp only [M1Interval.checkTree, Bool.and_eq_true] at hok
    obtain ⟨⟨_, hl⟩, hr⟩ := hok
    rcases le_total u ((((ul + uh) / 2 : ℕ) : ℝ) / U) with h | h
    · exact ihl hl ht1 ht2 hu1 h
    · exact ihr hr ht1 ht2 h hu2

private theorem checkSegTrees_sound {tl th : ℕ} (lo : ℕ) (segs : List (ℕ × ℕ × M1Interval.Tree))
    (hcov : M1Interval.uSegmentsOK lo segs = true)
    (hchk : M1Interval.checkSegTrees tl th segs = true)
    {t u : ℝ} (ht1 : (tl : ℝ) / U ≤ t) (ht2 : t ≤ (th : ℝ) / U)
    (hu1 : (lo : ℝ) / U ≤ u) (hu2 : u < 2) :
    t ^ 3 * (1 - m1Alpha * u * (1 + t)) + 2 * t ^ 3 * u * gaussMellinGram m1Widths m1GramC 1 t u ≤
      m1Profile u + t ^ 6 * m1Profile (t * u) := by
  induction segs generalizing lo with
  | nil =>
    simp only [M1Interval.uSegmentsOK] at hcov
    have heq : lo = M1Interval.uCoverEnd := Nat.eq_of_beq_eq_true hcov
    have h2 : (lo : ℝ) / U = 2 := by rw [heq]; norm_num [M1Interval.uCoverEnd, U, M1Interval.unit]
    linarith
  | cons seg rest ih =>
    rcases seg with ⟨ul, uh, tr⟩
    simp only [M1Interval.uSegmentsOK, M1Interval.checkSegTrees, Bool.and_eq_true] at hcov hchk
    obtain ⟨⟨hlo_eq, _⟩, hcov'⟩ := hcov
    have hlo : lo = ul := Nat.eq_of_beq_eq_true hlo_eq
    subst hlo
    rcases le_total u ((uh : ℝ) / U) with h | h
    · exact checkTree_sound tr hchk.1 ht1 ht2 hu1 h
    · exact ih uh hcov' hchk.2 h

/-! ## Section 6: Analytic Small-θ and Large-u Tails -/

private theorem phi_deriv (x : ℝ) : HasDerivAt phi ((x - 5) / 6 * Real.exp (-x / 2)) x := by
  unfold phi
  have h1 : HasDerivAt (fun z => 1 - z / 3) (-(1 / 3)) x := by
    rw [show (-(1 / 3) : ℝ) = 0 - 1 / 3 by ring]
    exact (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).div_const 3)
  have h2 : HasDerivAt (fun z => Real.exp (-z / 2)) (Real.exp (-x / 2) * (-(1 / 2))) x := by
    have hneg : HasDerivAt (fun z => -z / 2) (-(1 / 2)) x := by
      rw [show (-(1 / 2) : ℝ) = -1 / 2 by ring]
      exact (hasDerivAt_id' x).neg.div_const 2
    exact hneg.exp
  rw [show (x - 5) / 6 * Real.exp (-x / 2) =
      -(1 / 3) * Real.exp (-x / 2) + (1 - x / 3) * (Real.exp (-x / 2) * -(1 / 2)) by ring]
  exact h1.mul h2

private theorem phi_antitone_Icc : AntitoneOn phi (Set.Icc 0 5) :=
  antitoneOn_of_deriv_nonpos (convex_Icc 0 5)
    (fun x _ => (phi_deriv x).continuousAt.continuousWithinAt)
    (fun x _ => (phi_deriv x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(phi_deriv x).deriv]
      have hx5 : x ≤ 5 := (interior_subset hx).2
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le)

private theorem phi_monotone_Ici : MonotoneOn phi (Set.Ici 5) :=
  monotoneOn_of_deriv_nonneg (convex_Ici 5)
    (fun x _ => (phi_deriv x).continuousAt.continuousWithinAt)
    (fun x _ => (phi_deriv x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(phi_deriv x).deriv]
      have hx5 : 5 ≤ x := interior_subset hx
      exact mul_nonneg (by linarith) (Real.exp_pos _).le)

private theorem phi_le_one {x : ℝ} (hx : 0 ≤ x) : phi x ≤ 1 := by
  rcases le_total x 5 with h5 | h5
  · calc phi x ≤ phi 0 := phi_antitone_Icc ⟨le_rfl, by norm_num⟩ ⟨hx, h5⟩ hx
      _ = 1 := by unfold phi; norm_num
  · unfold phi
    have : 1 - x / 3 ≤ 0 := by linarith
    have := mul_nonpos_of_nonpos_of_nonneg this (Real.exp_pos (-x / 2)).le
    linarith

private theorem phi_ge_neg_inv18 {x : ℝ} (hx : 0 ≤ x) : -(1 / 18 : ℝ) ≤ phi x := by
  have h5_le : phi 5 ≤ phi x := by
    rcases le_total x 5 with h5 | h5
    · exact phi_antitone_Icc ⟨hx, h5⟩ ⟨by norm_num, le_rfl⟩ h5
    · exact phi_monotone_Ici (Set.mem_Ici.mpr le_rfl) h5 h5
  have he5 : (144 : ℝ) ≤ Real.exp 5 := by
    have he1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    calc (144 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 5 := by norm_num
      _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he1 5
      _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
  have he52 : (12 : ℝ) ≤ Real.exp (5 / 2 : ℝ) := by
    have hsq : Real.exp (5 / 2 : ℝ) ^ 2 = Real.exp 5 := by
      rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (5 / 2 : ℝ)]
  have hphi5 : -(1 / 18 : ℝ) ≤ phi 5 := by
    unfold phi
    have hneg : Real.exp (-(5 : ℝ) / 2) = (Real.exp (5 / 2 : ℝ))⁻¹ := by
      rw [neg_div, Real.exp_neg]
    rw [hneg]
    have hinv : (Real.exp (5 / 2 : ℝ))⁻¹ ≤ (12 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) he52
    linarith
  exact hphi5.trans h5_le

private theorem phi_le_of_ge {x0 x : ℝ} (hx0 : 0 ≤ x0) (h : x0 ≤ x) :
    phi x ≤ max 0 (phi x0) := by
  rcases le_total 3 x with h3 | h3
  · apply le_max_of_le_left
    unfold phi
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  · exact (phi_antitone_Icc ⟨hx0, h.trans (h3.trans (by norm_num))⟩
      ⟨hx0.trans h, h3.trans (by norm_num)⟩ h).trans (le_max_right _ _)

private theorem phi_ge_of_ge {x0 x : ℝ} (hx0 : 0 ≤ x0) (h : x0 ≤ x) :
    phi (max 5 x0) ≤ phi x := by
  rcases le_total x 5 with h5 | h5
  · have h50 : x0 ≤ 5 := h.trans h5
    rw [max_eq_left h50]
    exact phi_antitone_Icc ⟨hx0.trans h, h5⟩ ⟨by norm_num, le_rfl⟩ h5
  · exact phi_monotone_Ici (le_max_left 5 x0) h5 (max_le h5 h)

private theorem gaussMellinGram_factor_t3u {t u : ℝ} (ht : 0 < t) :
    2 * t ^ 3 * u * gaussMellinGram m1Widths m1GramC 1 t u =
      t ^ 3 * u * (2 * t ^ 3 * (M1Interval.certTerms.map fun tm =>
        termWeight tm * (kR (tm.p : ℝ) (tm.q : ℝ) t ^ (5/2 : ℝ) *
          phi (kV (tm.p : ℝ) (tm.q : ℝ) t * u ^ 2))).sum) := by
  have hterms_ge1 : ∀ tm ∈ M1Interval.certTerms, 1 ≤ tm.p ∧ 1 ≤ tm.q := by decide
  rw [gaussMellinGram_eq_terms]
  simp only [list_mul_sum, List.map_map]
  congr 1; apply List.map_congr_left
  intro tm htm
  have htm_p := hterms_ge1 tm htm
  have hk := gaussMellinKernel_eq_termKernel (p := (tm.p : ℝ)) (q := (tm.q : ℝ)) (t := t) (u := u)
    (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one htm_p.1)
    (by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one htm_p.2) ht
  dsimp [Function.comp, termKernel] at hk ⊢
  linear_combination termWeight tm * hk

private theorem small_theta_K0_bound {t u : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 32) :
    2 * t ^ 3 * (M1Interval.certTerms.map fun tm =>
      termWeight tm * (kR (tm.p : ℝ) (tm.q : ℝ) t ^ (5/2 : ℝ) *
        phi (kV (tm.p : ℝ) (tm.q : ℝ) t * u ^ 2))).sum ≤
      (M1Interval.smallThetaK0Hi : ℝ) / U := by
  have hterm_bd : ∀ l : List M1Interval.Term, (∀ tm ∈ l, 1 ≤ tm.p ∧ 1 ≤ tm.q) →
      (l.map fun tm => termWeight tm * (kR (tm.p : ℝ) (tm.q : ℝ) t ^ (5/2 : ℝ) *
        phi (kV (tm.p : ℝ) (tm.q : ℝ) t * u ^ 2))).sum ≤
      ((l.foldl (fun acc tm =>
        let r0_hi := (2 * tm.q * M1Interval.unit + tm.p - 1) / tm.p
        let r0 : M1Interval.NBox := ⟨0, r0_hi⟩
        let r52_hi := ((r0.mul r0).mul r0.root).hi
        let contrib := if tm.gPos then (tm.gAbs * r52_hi + M1Interval.unitM1) / M1Interval.unit
          else (tm.gAbs * r52_hi + 18 * M1Interval.unit - 1) / (18 * M1Interval.unit)
        acc + contrib) 0 : ℕ) : ℝ) / U := by
    intro l hl
    have hgen : ∀ (init : ℕ) (S : ℝ), S ≤ (init : ℝ) / U →
        S + (l.map fun tm => termWeight tm * (kR (tm.p : ℝ) (tm.q : ℝ) t ^ (5/2 : ℝ) *
          phi (kV (tm.p : ℝ) (tm.q : ℝ) t * u ^ 2))).sum ≤
        ((l.foldl (fun acc tm =>
          let r0_hi := (2 * tm.q * M1Interval.unit + tm.p - 1) / tm.p
          let r0 : M1Interval.NBox := ⟨0, r0_hi⟩
          let r52_hi := ((r0.mul r0).mul r0.root).hi
          let contrib := if tm.gPos then (tm.gAbs * r52_hi + M1Interval.unitM1) / M1Interval.unit
            else (tm.gAbs * r52_hi + 18 * M1Interval.unit - 1) / (18 * M1Interval.unit)
          acc + contrib) init : ℕ) : ℝ) / U := by
      induction l with
      | nil => intro init S hS; simpa using hS
      | cons tm rest ih =>
        intro init S hS
        have htm := hl tm (by simp)
        have hp_pos : (0 : ℝ) < (tm.p : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one htm.1
        have hq_pos : (0 : ℝ) < (tm.q : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one htm.2
        have hr_le : kR (tm.p : ℝ) (tm.q : ℝ) t ≤ 2 * (tm.q : ℝ) / (tm.p : ℝ) := by
          unfold kR kD
          rw [div_le_div_iff₀ (by positivity) hp_pos]
          nlinarith [sq_nonneg ((tm.q : ℝ) * t)]
        set r0_hi := (2 * tm.q * M1Interval.unit + tm.p - 1) / tm.p
        have hr0 : NHas ⟨0, r0_hi⟩ (kR (tm.p : ℝ) (tm.q : ℝ) t) := by
          refine ⟨by simpa using mul_nonneg (show 0 ≤ kR (tm.p : ℝ) (tm.q : ℝ) t by unfold kR kD; positivity) U_pos.le, ?_⟩
          have hc := nat_div_ceil (2 * tm.q * M1Interval.unit) tm.p (Nat.lt_of_lt_of_le Nat.zero_lt_one htm.1)
          have h1 : kR (tm.p : ℝ) (tm.q : ℝ) t * U ≤ 2 * (tm.q : ℝ) / (tm.p : ℝ) * U :=
            mul_le_mul_of_nonneg_right hr_le U_pos.le
          have h2 : 2 * (tm.q : ℝ) / (tm.p : ℝ) * U ≤ (r0_hi : ℝ) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hp_pos]
            push_cast at hc; simpa [U] using hc
          exact h1.trans h2
        have hr52 : NHas (((M1Interval.NBox.mk 0 r0_hi).mul ⟨0, r0_hi⟩).mul (M1Interval.NBox.mk 0 r0_hi).root)
            (kR (tm.p : ℝ) (tm.q : ℝ) t ^ (5/2 : ℝ)) := by
          rw [kR_rpow_eq_sq_sqrt hp_pos hq_pos, sq]
          exact nhas_mul (nhas_mul hr0 hr0) (nhas_root hr0)
        set r52_hi := (((M1Interval.NBox.mk 0 r0_hi).mul ⟨0, r0_hi⟩).mul (M1Interval.NBox.mk 0 r0_hi).root).hi
        have hr52_le : kR (tm.p : ℝ) (tm.q : ℝ) t ^ (5/2 : ℝ) ≤ (r52_hi : ℝ) / U :=
          (le_div_iff₀ U_pos).2 hr52.2
        have hx_nn : 0 ≤ kV (tm.p : ℝ) (tm.q : ℝ) t * u ^ 2 := by unfold kV kD; positivity
        have hcontrib : termWeight tm * (kR (tm.p : ℝ) (tm.q : ℝ) t ^ (5/2 : ℝ) *
            phi (kV (tm.p : ℝ) (tm.q : ℝ) t * u ^ 2)) ≤
            ((if tm.gPos then (tm.gAbs * r52_hi + M1Interval.unitM1) / M1Interval.unit
              else (tm.gAbs * r52_hi + 18 * M1Interval.unit - 1) / (18 * M1Interval.unit) : ℕ) : ℝ) / U := by
          unfold termWeight
          cases tm.gPos
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hphi := phi_ge_neg_inv18 hx_nn
            have h1 : -(kR (tm.p : ℝ) (tm.q : ℝ) t ^ (5/2 : ℝ) * phi (kV (tm.p : ℝ) (tm.q : ℝ) t * u ^ 2)) ≤
                (r52_hi : ℝ) / U * (1 / 18) := by
              have hr_nn : 0 ≤ kR (tm.p : ℝ) (tm.q : ℝ) t ^ (5/2 : ℝ) := by unfold kR kD; positivity
              nlinarith [mul_le_mul_of_nonneg_left hphi hr_nn, hr52_le]
            have h2 : -((tm.gAbs : ℝ) / U) * (kR (tm.p : ℝ) (tm.q : ℝ) t ^ (5/2 : ℝ) *
                phi (kV (tm.p : ℝ) (tm.q : ℝ) t * u ^ 2)) ≤
                (tm.gAbs : ℝ) / U * ((r52_hi : ℝ) / U) / 18 := by
              have := mul_le_mul_of_nonneg_left h1 (div_nonneg (Nat.cast_nonneg (α := ℝ) tm.gAbs) U_pos.le)
              linarith
            exact h2.trans (by simpa using nat_mul_div_c_unit_ceil tm.gAbs r52_hi 18 (by decide))
          · simp only [↓reduceIte]
            have hphi := phi_le_one hx_nn
            have h1 : kR (tm.p : ℝ) (tm.q : ℝ) t ^ (5/2 : ℝ) * phi (kV (tm.p : ℝ) (tm.q : ℝ) t * u ^ 2) ≤
                (r52_hi : ℝ) / U := by
              have hr_nn : 0 ≤ kR (tm.p : ℝ) (tm.q : ℝ) t ^ (5/2 : ℝ) := by unfold kR kD; positivity
              nlinarith [mul_le_mul_of_nonneg_left hphi hr_nn, hr52_le]
            have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (Nat.cast_nonneg (α := ℝ) tm.gAbs) U_pos.le)
            exact h2.trans (nat_mul_div_unit_ceil tm.gAbs r52_hi)
        have hnext := ih (fun x hx => hl x (by simp [hx]))
          (init + if tm.gPos then (tm.gAbs * r52_hi + M1Interval.unitM1) / M1Interval.unit
            else (tm.gAbs * r52_hi + 18 * M1Interval.unit - 1) / (18 * M1Interval.unit))
          (S + termWeight tm * (kR (tm.p : ℝ) (tm.q : ℝ) t ^ (5/2 : ℝ) *
            phi (kV (tm.p : ℝ) (tm.q : ℝ) t * u ^ 2)))
          (by rw [Nat.cast_add, add_div]; exact add_le_add hS hcontrib)
        simpa only [List.foldl_cons, List.map_cons, List.sum_cons, add_assoc] using hnext
    simpa using hgen 0 0 (by simp)
  have hterms_ge1 : ∀ tm ∈ M1Interval.certTerms, 1 ≤ tm.p ∧ 1 ≤ tm.q := by decide
  have hraw := hterm_bd M1Interval.certTerms hterms_ge1
  have hfinish : ∀ rawN : ℕ,
      (M1Interval.certTerms.map fun tm => termWeight tm * (kR (tm.p : ℝ) (tm.q : ℝ) t ^ (5/2 : ℝ) *
        phi (kV (tm.p : ℝ) (tm.q : ℝ) t * u ^ 2))).sum ≤ (rawN : ℝ) / U →
      2 * t ^ 3 * (M1Interval.certTerms.map fun tm => termWeight tm * (kR (tm.p : ℝ) (tm.q : ℝ) t ^ (5/2 : ℝ) *
        phi (kV (tm.p : ℝ) (tm.q : ℝ) t * u ^ 2))).sum ≤
      (((2 * (M1Interval.unit / 32768) * rawN + M1Interval.unitM1) / M1Interval.unit : ℕ) : ℝ) / U := by
    intro rawN hr
    have ht3 : t ^ 3 ≤ (1 / 32 : ℝ) ^ 3 := pow_le_pow_left₀ ht0.le ht1 3
    have hraw_nn : 0 ≤ (rawN : ℝ) / U := div_nonneg (Nat.cast_nonneg _) U_pos.le
    have h1 : 2 * t ^ 3 * (M1Interval.certTerms.map fun tm =>
        termWeight tm * (kR (tm.p : ℝ) (tm.q : ℝ) t ^ (5/2 : ℝ) *
          phi (kV (tm.p : ℝ) (tm.q : ℝ) t * u ^ 2))).sum ≤
        2 * (1 / 32 : ℝ) ^ 3 * ((rawN : ℝ) / U) := by
      calc _ ≤ 2 * t ^ 3 * ((rawN : ℝ) / U) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ ≤ 2 * (1 / 32 : ℝ) ^ 3 * ((rawN : ℝ) / U) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht3 (by norm_num)) hraw_nn
    have ht03 : ((M1Interval.unit / 32768 : ℕ) : ℝ) / U = (1 / 32 : ℝ) ^ 3 := by
      norm_num [U, M1Interval.unit]
    apply h1.trans
    have hL : 2 * (1 / 32 : ℝ) ^ 3 * ((rawN : ℝ) / U) =
        (((2 * (M1Interval.unit / 32768) : ℕ) : ℝ) / U) * ((rawN : ℝ) / U) := by
      rw [← ht03]; push_cast; ring
    rw [hL]
    exact nat_mul_div_unit_ceil (2 * (M1Interval.unit / 32768)) rawN
  unfold M1Interval.smallThetaK0Hi
  exact hfinish _ hraw

private theorem small_theta_tail {t u : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 32) (hu : 0 < u) :
    t ^ 3 * (1 - m1Alpha * u * (1 + t)) + 2 * t ^ 3 * u * gaussMellinGram m1Widths m1GramC 1 t u ≤
      m1Profile u + t ^ 6 * m1Profile (t * u) := by
  have hok := M1Interval.small_theta_tail_ok
  unfold M1Interval.smallThetaTailOK at hok
  dsimp only at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hB_pos_b, hB_end_b⟩, hknots_ok⟩ := hok
  have hK0 := small_theta_K0_bound (u := u) ht0 ht1
  -- Rewrite LHS using K0 and B_lo = (certAlpha - smallThetaK0Hi) / U
  set bLoN := M1Interval.certAlpha - M1Interval.smallThetaK0Hi
  have hK0_lt : M1Interval.smallThetaK0Hi + 1 ≤ M1Interval.certAlpha := Nat.le_of_ble_eq_true hB_pos_b
  have hbLo_eq : (bLoN : ℝ) / U = m1Alpha - (M1Interval.smallThetaK0Hi : ℝ) / U := by
    rw [← m1Alpha_eq]
    dsimp [bLoN]
    rw [Nat.cast_sub (by omega : M1Interval.smallThetaK0Hi ≤ M1Interval.certAlpha), sub_div]
  have hgauss : 2 * t ^ 3 * u * gaussMellinGram m1Widths m1GramC 1 t u ≤
      t ^ 3 * u * ((M1Interval.smallThetaK0Hi : ℝ) / U) := by
    rw [gaussMellinGram_factor_t3u ht0]
    exact mul_le_mul_of_nonneg_left hK0 (by positivity)
  have hmain : t ^ 3 * (1 - m1Alpha * u * (1 + t)) +
      2 * t ^ 3 * u * gaussMellinGram m1Widths m1GramC 1 t u ≤
      t ^ 3 * (1 - (bLoN : ℝ) / U * u) := by
    have hαt : 0 ≤ m1Alpha * u * t := by unfold m1Alpha; positivity
    have h1 : t ^ 3 * (1 - m1Alpha * u * (1 + t)) + t ^ 3 * u * ((M1Interval.smallThetaK0Hi : ℝ) / U) ≤
        t ^ 3 * (1 - (bLoN : ℝ) / U * u) := by
      have hmul : 0 ≤ t ^ 3 * (m1Alpha * u * t) := mul_nonneg (pow_nonneg ht0.le 3) hαt
      have hEq : t ^ 3 * (1 - (bLoN : ℝ) / U * u) -
          (t ^ 3 * (1 - m1Alpha * u * (1 + t)) + t ^ 3 * u * ((M1Interval.smallThetaK0Hi : ℝ) / U)) =
          t ^ 3 * (m1Alpha * u * t) := by rw [hbLo_eq]; ring
      linarith [hmul, hEq]
    linarith [hgauss, h1]
  have htu_nn : 0 ≤ t ^ 6 * m1Profile (t * u) :=
    mul_nonneg (pow_nonneg ht0.le 6) (m1Profile_nonneg (mul_pos ht0 hu).le)
  -- Case 1: 1 - (bLoN / U) * u ≤ 0 -> LHS ≤ 0 ≤ RHS
  rcases le_total (1 - (bLoN : ℝ) / U * u) 0 with hneg | hpos
  · have : t ^ 3 * (1 - (bLoN : ℝ) / U * u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht0.le 3) hneg
    linarith [m1Profile_nonneg hu.le, htu_nn]
  -- Case 2: 0 ≤ 1 - (bLoN / U) * u -> bound by (1/32)^3 * (1 - (bLoN / U) * u) ≤ m1Profile u
  have hstep : t ^ 3 * (1 - (bLoN : ℝ) / U * u) ≤ (1 / 32 : ℝ) ^ 3 * (1 - (bLoN : ℝ) / U * u) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0.le ht1 3) hpos
  suffices hlin : (1 / 32 : ℝ) ^ 3 * (1 - (bLoN : ℝ) / U * u) ≤ m1Profile u by
    linarith [hmain, hstep, htu_nn]
  -- Since (bLoN / U) * (3/2) ≥ 1, we have u ≤ 3/2 = 1649267441664 / U!
  have hb_end : 1 ≤ (bLoN : ℝ) / U * ((1649267441664 : ℝ) / U) := by
    have hnat : M1Interval.unit ≤ (bLoN * 1649267441664) / M1Interval.unit := Nat.le_of_ble_eq_true hB_end_b
    have hr : (1 : ℝ) ≤ (((bLoN * 1649267441664) / M1Interval.unit : ℕ) : ℝ) / U := by
      rw [one_le_div U_pos]; exact_mod_cast hnat
    exact hr.trans (nat_mul_div_unit_floor bLoN 1649267441664)
  have hu_le_end : u ≤ (1649267441664 : ℝ) / U := by
    have hb_pos : 0 < (bLoN : ℝ) / U := div_pos (by exact_mod_cast Nat.sub_pos_of_lt (by omega : M1Interval.smallThetaK0Hi < M1Interval.certAlpha)) U_pos
    have h1 : (bLoN : ℝ) / U * u ≤ 1 := by linarith
    exact le_of_mul_le_mul_left (h1.trans hb_end) hb_pos
  -- On every knot (xk, hk) ∈ certKnots.zip certHeights, (1/32)^3 * (1 - (bLoN/U)*(xk/U)) ≤ hk/U
  have hknot_le : ∀ xk hk, (xk, hk) ∈ M1Interval.certKnots.zip M1Interval.certHeights →
      (1 / 32 : ℝ) ^ 3 * (1 - (bLoN : ℝ) / U * ((xk : ℝ) / U)) ≤ (hk : ℝ) / U := by
    intro xk hk hmem
    have hmem_ok := List.all_eq_true.mp hknots_ok (xk, hk) hmem
    dsimp only at hmem_ok
    have hr : (((M1Interval.unit / 32768) * (M1Interval.unit - (bLoN * xk) / M1Interval.unit) +
        M1Interval.unitM1) / M1Interval.unit : ℕ) ≤ hk := Nat.le_of_ble_eq_true hmem_ok
    have hsub : 1 - (bLoN : ℝ) / U * ((xk : ℝ) / U) ≤
        ((M1Interval.unit - (bLoN * xk) / M1Interval.unit : ℕ) : ℝ) / U := by
      have hf := nat_mul_div_unit_floor bLoN xk
      have h1 : 1 - ((bLoN * xk / M1Interval.unit : ℕ) : ℝ) / U =
          (U - ((bLoN * xk / M1Interval.unit : ℕ) : ℝ)) / U := by field_simp [U_pos.ne']
      calc 1 - (bLoN : ℝ) / U * ((xk : ℝ) / U)
          ≤ 1 - ((bLoN * xk / M1Interval.unit : ℕ) : ℝ) / U := by linarith
        _ = (U - ((bLoN * xk / M1Interval.unit : ℕ) : ℝ)) / U := h1
        _ ≤ ((M1Interval.unit - (bLoN * xk) / M1Interval.unit : ℕ) : ℝ) / U :=
            div_le_div_of_nonneg_right (nat_sub_ge M1Interval.unit _) U_pos.le
    have ht03 : ((M1Interval.unit / 32768 : ℕ) : ℝ) / U = (1 / 32 : ℝ) ^ 3 := by
      norm_num [U, M1Interval.unit]
    calc (1 / 32 : ℝ) ^ 3 * (1 - (bLoN : ℝ) / U * ((xk : ℝ) / U))
        ≤ ((M1Interval.unit / 32768 : ℕ) : ℝ) / U *
            (((M1Interval.unit - (bLoN * xk) / M1Interval.unit : ℕ) : ℝ) / U) := by
          rw [ht03]; exact mul_le_mul_of_nonneg_left hsub (by positivity)
      _ ≤ ((((M1Interval.unit / 32768) * (M1Interval.unit - (bLoN * xk) / M1Interval.unit) +
            M1Interval.unitM1) / M1Interval.unit : ℕ) : ℝ) / U :=
          nat_mul_div_unit_ceil _ _
      _ ≤ (hk : ℝ) / U := div_le_div_of_nonneg_right (by exact_mod_cast hr) U_pos.le
  -- On every segment (x0, x1, y0, y1) ∈ certSegments, both endpoints satisfy the linear bound!
  have hseg : ∀ s ∈ M1Interval.certSegments, (s.1 : ℝ) / U ≤ u → u ≤ (s.2.1 : ℝ) / U →
      (1 / 32 : ℝ) ^ 3 * (1 - (bLoN : ℝ) / U * u) ≤ m1Profile u := by
    intro s hs hu1 hu2
    have hmem : (s.1, s.2.2.1) ∈ M1Interval.certKnots.zip M1Interval.certHeights ∧
        (s.2.1, s.2.2.2) ∈ M1Interval.certKnots.zip M1Interval.certHeights ∧ s.1 < s.2.1 := by
      have hall : ∀ t ∈ M1Interval.certSegments,
          (t.1, t.2.2.1) ∈ M1Interval.certKnots.zip M1Interval.certHeights ∧
          (t.2.1, t.2.2.2) ∈ M1Interval.certKnots.zip M1Interval.certHeights ∧ t.1 < t.2.1 := by decide
      exact hall s hs
    have hl := hknot_le s.1 s.2.2.1 hmem.1
    have hr := hknot_le s.2.1 s.2.2.2 hmem.2.1
    rw [m1Profile_eq_seg s hs u hu1 hu2]
    set dx := (s.2.1 : ℝ) / U - (s.1 : ℝ) / U
    have hdx_ne : dx ≠ 0 := (sub_pos.mpr (div_lt_div_of_pos_right (by exact_mod_cast hmem.2.2) U_pos)).ne'
    have haff (z : ℝ) : segInterp s.1 s.2.1 s.2.2.1 s.2.2.2 z =
        (((s.2.2.1 : ℝ) / U * ((s.2.1 : ℝ) / U) - (s.2.2.2 : ℝ) / U * ((s.1 : ℝ) / U)) / dx) +
        (((s.2.2.2 : ℝ) / U - (s.2.2.1 : ℝ) / U) / dx) * z := by
      unfold segInterp; dsimp [dx]; field_simp [hdx_ne, U_pos.ne']; ring
    have hlin_eq (z : ℝ) : (1 / 32 : ℝ) ^ 3 * (1 - (bLoN : ℝ) / U * z) =
        (1 / 32 : ℝ) ^ 3 + (-(1 / 32 : ℝ) ^ 3 * ((bLoN : ℝ) / U)) * z := by ring
    rw [haff, hlin_eq]
    apply affine_le_of_endpoints _ _ hu1 hu2
    · rw [← haff, ← hlin_eq, segInterp_left hmem.2.2]; exact hl
    · rw [← haff, ← hlin_eq, segInterp_right hmem.2.2]; exact hr
  obtain ⟨s, hs, hu1, hu2⟩ := mem_certSegments_of_Icc hu.le hu_le_end
  exact hseg s hs hu1 hu2

private theorem large_u_tail_term_bd {tl : ℕ} {tl2 : M1Interval.NBox} {t u : ℝ}
    (htl_pos : 0 < tl) (ht1 : (tl : ℝ) / U ≤ t) (hu : 2 ≤ u)
    (htl2 : NHas tl2 (((tl : ℝ) / U) ^ 2))
    (l : List M1Interval.Term) (hl : ∀ tm ∈ l, 1 ≤ tm.p ∧ 1 ≤ tm.q) :
    (l.map fun tm => termWeight tm * (kR (tm.p : ℝ) (tm.q : ℝ) t ^ (5/2 : ℝ) *
      phi (kV (tm.p : ℝ) (tm.q : ℝ) t * u ^ 2))).sum ≤
    ((l.foldl (fun acc tm =>
      let p2 := tm.p * tm.p; let q2 := tm.q * tm.q
      let dl : M1Interval.NBox := ⟨p2 * M1Interval.unit + q2 * tl2.lo, p2 * M1Interval.unit + q2 * tl2.hi⟩
      let inv_dl := dl.recipGe1
      let rl := inv_dl.scale (2 * tm.p * tm.q)
      let r52_hi := ((rl.mul rl).mul rl.root).hi
      let v_lo := ((tl2.scale (p2 * q2)).mul inv_dl).lo
      let x0_lo := 4 * v_lo
      let contrib := if tm.gPos then
        if Nat.ble (3 * M1Interval.unit) x0_lo then 0 else
          let e_hi := M1Interval.expNegNatHi (x0_lo / 2)
          let f_hi := M1Interval.unit - x0_lo / 3
          let ph_ub := (f_hi * e_hi + M1Interval.unitM1) / M1Interval.unit
          (tm.gAbs * ((r52_hi * ph_ub + M1Interval.unitM1) / M1Interval.unit) + M1Interval.unitM1) / M1Interval.unit
      else
        let x1 := if Nat.ble (5 * M1Interval.unit) x0_lo then x0_lo else 5 * M1Interval.unit
        let e_hi := M1Interval.expNegNatHi (x1 / 2)
        let f_hi := (x1 + 2) / 3 - M1Interval.unit
        let ph_neg := (f_hi * e_hi + M1Interval.unitM1) / M1Interval.unit
        (tm.gAbs * ((r52_hi * ph_neg + M1Interval.unitM1) / M1Interval.unit) + M1Interval.unitM1) / M1Interval.unit
      acc + contrib) 0 : ℕ) : ℝ) / U := by
  set tlr : ℝ := (tl : ℝ) / U
  have htlr_pos : 0 < tlr := div_pos (by exact_mod_cast htl_pos) U_pos
  have hgen : ∀ (init : ℕ) (S : ℝ), S ≤ (init : ℝ) / U →
      S + (l.map fun tm => termWeight tm * (kR (tm.p : ℝ) (tm.q : ℝ) t ^ (5/2 : ℝ) *
        phi (kV (tm.p : ℝ) (tm.q : ℝ) t * u ^ 2))).sum ≤
      ((l.foldl (fun acc tm =>
        let p2 := tm.p * tm.p; let q2 := tm.q * tm.q
        let dl : M1Interval.NBox := ⟨p2 * M1Interval.unit + q2 * tl2.lo, p2 * M1Interval.unit + q2 * tl2.hi⟩
        let inv_dl := dl.recipGe1
        let rl := inv_dl.scale (2 * tm.p * tm.q)
        let r52_hi := ((rl.mul rl).mul rl.root).hi
        let v_lo := ((tl2.scale (p2 * q2)).mul inv_dl).lo
        let x0_lo := 4 * v_lo
        let contrib := if tm.gPos then
          if Nat.ble (3 * M1Interval.unit) x0_lo then 0 else
            let e_hi := M1Interval.expNegNatHi (x0_lo / 2)
            let f_hi := M1Interval.unit - x0_lo / 3
            let ph_ub := (f_hi * e_hi + M1Interval.unitM1) / M1Interval.unit
            (tm.gAbs * ((r52_hi * ph_ub + M1Interval.unitM1) / M1Interval.unit) + M1Interval.unitM1) / M1Interval.unit
        else
          let x1 := if Nat.ble (5 * M1Interval.unit) x0_lo then x0_lo else 5 * M1Interval.unit
          let e_hi := M1Interval.expNegNatHi (x1 / 2)
          let f_hi := (x1 + 2) / 3 - M1Interval.unit
          let ph_neg := (f_hi * e_hi + M1Interval.unitM1) / M1Interval.unit
          (tm.gAbs * ((r52_hi * ph_neg + M1Interval.unitM1) / M1Interval.unit) + M1Interval.unitM1) / M1Interval.unit
        acc + contrib) init : ℕ) : ℝ) / U := by
    induction l with
    | nil => intro init S hS; simpa using hS
    | cons tm rest ih =>
      intro init S hS
      have htm := hl tm (by simp)
      let p : ℝ := (tm.p : ℝ); let q : ℝ := (tm.q : ℝ)
      have hp_pos : 0 < p := by dsimp [p]; exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one htm.1
      have hq_pos : 0 < q := by dsimp [q]; exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one htm.2
      have hp1 : (1 : ℝ) ≤ p := by dsimp [p]; exact_mod_cast htm.1
      let p2 := tm.p * tm.p; let q2 := tm.q * tm.q
      let dl : M1Interval.NBox := ⟨p2 * M1Interval.unit + q2 * tl2.lo, p2 * M1Interval.unit + q2 * tl2.hi⟩
      have hdl : NHas dl (kD p q tlr) := by
        have := nhas_add (show NHas ⟨p2 * M1Interval.unit, p2 * M1Interval.unit⟩ (p ^ 2) by
          simp [NHas, p2, p, U, sq]) (nhas_scale q2 htl2)
        simpa [dl, M1Interval.NBox.add, M1Interval.NBox.scale, kD, q2, q, sq] using this
      have hinv_dl : NHas dl.recipGe1 (kD p q tlr)⁻¹ :=
        nhas_recipGe1 hdl (by
          unfold kD
          have h1 : (1 : ℝ) ≤ p ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hp1 2
          linarith [mul_nonneg (sq_nonneg q) (sq_nonneg tlr)])
      let rl := dl.recipGe1.scale (2 * tm.p * tm.q)
      have hrl : NHas rl (kR p q tlr) := by
        simpa [rl, kR, div_eq_mul_inv, p, q, mul_assoc] using nhas_scale (2 * tm.p * tm.q) hinv_dl
      have hr52_l : NHas ((rl.mul rl).mul rl.root) (kR p q tlr ^ (5/2 : ℝ)) := by
        rw [kR_rpow_eq_sq_sqrt hp_pos hq_pos, sq]
        exact nhas_mul (nhas_mul hrl hrl) (nhas_root hrl)
      let r52_hi := ((rl.mul rl).mul rl.root).hi
      have hd_mono : kD p q tlr ≤ kD p q t := by unfold kD; gcongr
      have hr_mono : kR p q t ≤ kR p q tlr :=
        div_le_div_of_nonneg_left (by positivity) (by unfold kD; positivity) hd_mono
      have hr52_le : kR p q t ^ (5/2 : ℝ) ≤ (r52_hi : ℝ) / U :=
        (Real.rpow_le_rpow (by unfold kR kD; positivity) hr_mono (by norm_num)).trans ((le_div_iff₀ U_pos).2 hr52_l.2)
      have hvl : NHas ((tl2.scale (p2 * q2)).mul dl.recipGe1) (kV p q tlr) := by
        simpa [kV, div_eq_mul_inv, p2, q2, p, q, sq, mul_assoc] using
          nhas_mul (nhas_scale (p2 * q2) htl2) hinv_dl
      let v_lo := ((tl2.scale (p2 * q2)).mul dl.recipGe1).lo
      let x0_lo := 4 * v_lo
      have hv_mono : kV p q tlr ≤ kV p q t := by
        unfold kV kD
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq : tlr ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ htlr_pos.le ht1 2
        have hdiff : (p ^ 2 * q ^ 2 * t ^ 2) * (p ^ 2 + q ^ 2 * tlr ^ 2) -
            (p ^ 2 * q ^ 2 * tlr ^ 2) * (p ^ 2 + q ^ 2 * t ^ 2) =
            p ^ 4 * q ^ 2 * (t ^ 2 - tlr ^ 2) := by ring
        have hnn : 0 ≤ p ^ 4 * q ^ 2 * (t ^ 2 - tlr ^ 2) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hsq)
        linarith
      have hx0_le : (x0_lo : ℝ) / U ≤ kV p q t * u ^ 2 := by
        have hv_lo_le : (v_lo : ℝ) / U ≤ kV p q tlr := (div_le_iff₀ U_pos).2 hvl.1
        have hu2 : (4 : ℝ) ≤ u ^ 2 := by
          calc (4 : ℝ) = 2 ^ 2 := by norm_num
            _ ≤ u ^ 2 := pow_le_pow_left₀ (by norm_num) hu 2
        have : (x0_lo : ℝ) / U = 4 * ((v_lo : ℝ) / U) := by dsimp [x0_lo]; push_cast; ring
        rw [this]
        calc 4 * ((v_lo : ℝ) / U) ≤ 4 * kV p q t := by linarith [hv_lo_le, hv_mono]
          _ ≤ u ^ 2 * kV p q t := mul_le_mul_of_nonneg_right hu2 (by unfold kV kD; positivity)
          _ = kV p q t * u ^ 2 := mul_comm _ _
      have hr_nn : 0 ≤ kR p q t ^ (5/2 : ℝ) := by unfold kR kD; positivity
      have hmul_ceil : ∀ (A B : ℕ), (A : ℝ) / U * ((B : ℝ) / U) ≤
          (((A * B + M1Interval.unitM1) / M1Interval.unit : ℕ) : ℝ) / U := nat_mul_div_unit_ceil
      have hcontrib : termWeight tm * (kR p q t ^ (5/2 : ℝ) * phi (kV p q t * u ^ 2)) ≤
          ((if tm.gPos then
            if Nat.ble (3 * M1Interval.unit) x0_lo then 0 else
              let e_hi := M1Interval.expNegNatHi (x0_lo / 2)
              let f_hi := M1Interval.unit - x0_lo / 3
              let ph_ub := (f_hi * e_hi + M1Interval.unitM1) / M1Interval.unit
              (tm.gAbs * ((r52_hi * ph_ub + M1Interval.unitM1) / M1Interval.unit) + M1Interval.unitM1) / M1Interval.unit
          else
            let x1 := if Nat.ble (5 * M1Interval.unit) x0_lo then x0_lo else 5 * M1Interval.unit
            let e_hi := M1Interval.expNegNatHi (x1 / 2)
            let f_hi := (x1 + 2) / 3 - M1Interval.unit
            let ph_neg := (f_hi * e_hi + M1Interval.unitM1) / M1Interval.unit
            (tm.gAbs * ((r52_hi * ph_neg + M1Interval.unitM1) / M1Interval.unit) + M1Interval.unitM1) / M1Interval.unit
          : ℕ) : ℝ) / U := by
        unfold termWeight
        cases tm.gPos
        · simp only [Bool.false_eq_true, ↓reduceIte]
          let x1 := if Nat.ble (5 * M1Interval.unit) x0_lo then x0_lo else 5 * M1Interval.unit
          have hx1_eq : (x1 : ℝ) / U = max 5 ((x0_lo : ℝ) / U) := by
            dsimp [x1]; split
            · rename_i hge
              have : (5 : ℝ) ≤ (x0_lo : ℝ) / U := by
                have h' : (5 * M1Interval.unit : ℝ) ≤ (x0_lo : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hge
                rw [le_div_iff₀ U_pos]; simpa [U] using h'
              exact (max_eq_right this).symm
            · rename_i hlt
              have hnat : x0_lo < 5 * M1Interval.unit := Nat.lt_of_not_le fun hc => hlt (Nat.ble_eq_true_of_le hc)
              have : (x0_lo : ℝ) / U ≤ 5 := by
                have h' : (x0_lo : ℝ) ≤ (5 * M1Interval.unit : ℝ) := by exact_mod_cast hnat.le
                rw [div_le_iff₀ U_pos]; simpa [U] using h'
              rw [max_eq_left this]; push_cast; exact mul_div_cancel_right₀ (5 : ℝ) U_pos.ne'
          have hphi_ge : phi ((x1 : ℝ) / U) ≤ phi (kV p q t * u ^ 2) := by
            rw [hx1_eq]; exact phi_ge_of_ge (div_nonneg (Nat.cast_nonneg _) U_pos.le) hx0_le
          have hx1_ge5 : 5 * M1Interval.unit ≤ x1 := by
            dsimp [x1]; split
            · rename_i hge; exact Nat.le_of_ble_eq_true hge
            · exact le_rfl
          have hf_le : ((x1 : ℝ) / U) / 3 - 1 ≤ (((x1 + 2) / 3 - M1Interval.unit : ℕ) : ℝ) / U := by
            have hc := nat_div_ceil x1 3 (by decide)
            have hm : x1 + 3 - 1 = x1 + 2 := by omega
            rw [hm] at hc
            have h1 : (x1 : ℝ) / 3 - U ≤ (((x1 + 2) / 3 - M1Interval.unit : ℕ) : ℝ) := by
              have : (x1 : ℝ) / 3 ≤ (((x1 + 2) / 3 : ℕ) : ℝ) := by
                rw [div_le_iff₀ (by norm_num)]; simpa using hc
              exact (by linarith : _ ≤ (((x1 + 2) / 3 : ℕ) : ℝ) - U).trans (nat_sub_ge _ _)
            have hrew : ((x1 : ℝ) / U) / 3 - 1 = ((x1 : ℝ) / 3 - U) / U := by
              field_simp [U_pos.ne']
            rw [hrew]
            exact div_le_div_of_nonneg_right h1 U_pos.le
          have he_le : Real.exp (-((x1 : ℝ) / U) / 2) ≤ (M1Interval.expNegNatHi (x1 / 2) : ℝ) / U := by
            have hf : ((x1 / 2 : ℕ) : ℝ) * 2 ≤ (x1 : ℝ) := by simpa using nat_div_floor x1 2
            have hhalf : ((x1 / 2 : ℕ) : ℝ) / U ≤ ((x1 : ℝ) / U) / 2 := by
              rw [div_div, div_le_div_iff₀ U_pos (mul_pos U_pos (by norm_num))]
              rw [show ((x1 / 2 : ℕ) : ℝ) * (U * 2) = (((x1 / 2 : ℕ) : ℝ) * 2) * U by ring]
              exact mul_le_mul_of_nonneg_right hf U_pos.le
            exact (Real.exp_le_exp.mpr (by linarith)).trans ((le_div_iff₀ U_pos).2 (le_exp_neg_nat_hi (x1 / 2)))
          have hneg_phi : -phi (kV p q t * u ^ 2) ≤
              (((((x1 + 2) / 3 - M1Interval.unit) * M1Interval.expNegNatHi (x1 / 2) + M1Interval.unitM1) / M1Interval.unit : ℕ) : ℝ) / U := by
            have h0 : -phi ((x1 : ℝ) / U) = (((x1 : ℝ) / U) / 3 - 1) * Real.exp (-((x1 : ℝ) / U) / 2) := by
              unfold phi; ring
            have hpos_f : 0 ≤ ((x1 : ℝ) / U) / 3 - 1 := by
              have : (5 : ℝ) ≤ (x1 : ℝ) / U := by
                rw [le_div_iff₀ U_pos]; have : (5 * M1Interval.unit : ℝ) ≤ (x1 : ℝ) := by exact_mod_cast hx1_ge5
                simpa [U] using this
              linarith
            calc -phi (kV p q t * u ^ 2) ≤ -phi ((x1 : ℝ) / U) := by linarith
              _ = (((x1 : ℝ) / U) / 3 - 1) * Real.exp (-((x1 : ℝ) / U) / 2) := h0
              _ ≤ ((((x1 + 2) / 3 - M1Interval.unit : ℕ) : ℝ) / U) * ((M1Interval.expNegNatHi (x1 / 2) : ℝ) / U) :=
                  mul_le_mul hf_le he_le (Real.exp_pos _).le (hpos_f.trans hf_le)
              _ ≤ _ := hmul_ceil _ _
          let ph_neg := (((x1 + 2) / 3 - M1Interval.unit) * M1Interval.expNegNatHi (x1 / 2) + M1Interval.unitM1) / M1Interval.unit
          have h1 : -(kR p q t ^ (5/2 : ℝ) * phi (kV p q t * u ^ 2)) ≤
              (((r52_hi * ph_neg + M1Interval.unitM1) / M1Interval.unit : ℕ) : ℝ) / U := by
            calc -(kR p q t ^ (5/2 : ℝ) * phi (kV p q t * u ^ 2))
                = kR p q t ^ (5/2 : ℝ) * (-phi (kV p q t * u ^ 2)) := by ring
              _ ≤ ((r52_hi : ℝ) / U) * ((ph_neg : ℝ) / U) := by
                  rcases le_total (-phi (kV p q t * u ^ 2)) 0 with hn | hp
                  · exact (mul_nonpos_of_nonneg_of_nonpos hr_nn hn).trans
                      (mul_nonneg (div_nonneg (Nat.cast_nonneg _) U_pos.le)
                        (div_nonneg (Nat.cast_nonneg _) U_pos.le))
                  · exact mul_le_mul hr52_le hneg_phi hp (div_nonneg (Nat.cast_nonneg _) U_pos.le)
              _ ≤ _ := hmul_ceil r52_hi ph_neg
          have h2 : -((tm.gAbs : ℝ) / U) * (kR p q t ^ (5/2 : ℝ) * phi (kV p q t * u ^ 2)) ≤
              ((tm.gAbs : ℝ) / U) * ((((r52_hi * ph_neg + M1Interval.unitM1) / M1Interval.unit : ℕ) : ℝ) / U) := by
            have := mul_le_mul_of_nonneg_left h1 (div_nonneg (Nat.cast_nonneg (α := ℝ) tm.gAbs) U_pos.le)
            linarith
          exact h2.trans (hmul_ceil tm.gAbs _)
        · simp only [↓reduceIte]
          split
          · rename_i hge3
            have hx_ge3 : (3 : ℝ) ≤ kV p q t * u ^ 2 := by
              have h3 : (3 * M1Interval.unit : ℝ) ≤ (x0_lo : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hge3
              have h3' : (3 : ℝ) ≤ (x0_lo : ℝ) / U := by
                rw [le_div_iff₀ U_pos]; simpa [U] using h3
              exact h3'.trans hx0_le
            have hphi0 : phi (kV p q t * u ^ 2) ≤ 0 := by
              unfold phi; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
            simp only [Nat.cast_zero, zero_div]
            exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg (Nat.cast_nonneg _) U_pos.le)
              (mul_nonpos_of_nonneg_of_nonpos hr_nn hphi0)
          · rename_i hlt3
            have hx0_lt3 : x0_lo < 3 * M1Interval.unit := Nat.lt_of_not_le fun hc => hlt3 (Nat.ble_eq_true_of_le hc)
            have hphi_le : phi (kV p q t * u ^ 2) ≤ max 0 (phi ((x0_lo : ℝ) / U)) :=
              phi_le_of_ge (div_nonneg (Nat.cast_nonneg _) U_pos.le) hx0_le
            have hf_le : 1 - ((x0_lo : ℝ) / U) / 3 ≤ ((M1Interval.unit - x0_lo / 3 : ℕ) : ℝ) / U := by
              have hf := nat_div_floor x0_lo 3
              have h1 : ((x0_lo / 3 : ℕ) : ℝ) ≤ (x0_lo : ℝ) / 3 := by
                rw [le_div_iff₀ (by norm_num)]; simpa using hf
              have h2 : U - (x0_lo : ℝ) / 3 ≤ ((M1Interval.unit - x0_lo / 3 : ℕ) : ℝ) :=
                (by linarith : _ ≤ U - ((x0_lo / 3 : ℕ) : ℝ)).trans (nat_sub_ge _ _)
              have hrew : 1 - ((x0_lo : ℝ) / U) / 3 = (U - (x0_lo : ℝ) / 3) / U := by
                field_simp [U_pos.ne']
              rw [hrew]
              exact div_le_div_of_nonneg_right h2 U_pos.le
            have he_le : Real.exp (-((x0_lo : ℝ) / U) / 2) ≤ (M1Interval.expNegNatHi (x0_lo / 2) : ℝ) / U := by
              have hf : ((x0_lo / 2 : ℕ) : ℝ) * 2 ≤ (x0_lo : ℝ) := by simpa using nat_div_floor x0_lo 2
              have hhalf : ((x0_lo / 2 : ℕ) : ℝ) / U ≤ ((x0_lo : ℝ) / U) / 2 := by
                rw [div_div, div_le_div_iff₀ U_pos (mul_pos U_pos (by norm_num))]
                rw [show ((x0_lo / 2 : ℕ) : ℝ) * (U * 2) = (((x0_lo / 2 : ℕ) : ℝ) * 2) * U by ring]
                exact mul_le_mul_of_nonneg_right hf U_pos.le
              exact (Real.exp_le_exp.mpr (by linarith)).trans ((le_div_iff₀ U_pos).2 (le_exp_neg_nat_hi (x0_lo / 2)))
            let ph_ub := ((M1Interval.unit - x0_lo / 3) * M1Interval.expNegNatHi (x0_lo / 2) + M1Interval.unitM1) / M1Interval.unit
            have hph_bd : phi (kV p q t * u ^ 2) ≤ (ph_ub : ℝ) / U := by
              apply hphi_le.trans
              apply max_le (div_nonneg (Nat.cast_nonneg _) U_pos.le)
              unfold phi
              have hf_nn : 0 ≤ 1 - ((x0_lo : ℝ) / U) / 3 := by
                have : (x0_lo : ℝ) / U ≤ 3 := by
                  rw [div_le_iff₀ U_pos]; have : (x0_lo : ℝ) ≤ (3 * M1Interval.unit : ℝ) := by exact_mod_cast hx0_lt3.le
                  simpa [U] using this
                linarith
              calc (1 - ((x0_lo : ℝ) / U) / 3) * Real.exp (-((x0_lo : ℝ) / U) / 2)
                  ≤ (((M1Interval.unit - x0_lo / 3 : ℕ) : ℝ) / U) * ((M1Interval.expNegNatHi (x0_lo / 2) : ℝ) / U) :=
                    mul_le_mul hf_le he_le (Real.exp_pos _).le (hf_nn.trans hf_le)
                _ ≤ _ := hmul_ceil _ _
            have h1 : kR p q t ^ (5/2 : ℝ) * phi (kV p q t * u ^ 2) ≤
                (((r52_hi * ph_ub + M1Interval.unitM1) / M1Interval.unit : ℕ) : ℝ) / U := by
              rcases le_total (phi (kV p q t * u ^ 2)) 0 with hn | hp
              · exact (mul_nonpos_of_nonneg_of_nonpos hr_nn hn).trans (div_nonneg (Nat.cast_nonneg _) U_pos.le)
              · exact (mul_le_mul hr52_le hph_bd hp (div_nonneg (Nat.cast_nonneg _) U_pos.le)).trans (hmul_ceil r52_hi ph_ub)
            exact (mul_le_mul_of_nonneg_left h1 (div_nonneg (Nat.cast_nonneg _) U_pos.le)).trans (hmul_ceil tm.gAbs _)
      have hnext := ih (fun x hx => hl x (by simp [hx])) _
        (S + termWeight tm * (kR p q t ^ (5/2 : ℝ) * phi (kV p q t * u ^ 2)))
        (by rw [Nat.cast_add, add_div]; exact add_le_add hS hcontrib)
      simpa only [List.foldl_cons, List.map_cons, List.sum_cons, add_assoc] using hnext
  simpa using hgen 0 0 (by simp)

private theorem large_u_tail_finish {tl th3_hi rawN : ℕ} {t u : ℝ}
    (htl_pos : 0 < tl) (ht1 : (tl : ℝ) / U ≤ t) (hu : 2 ≤ u)
    (hth3 : t ^ 3 ≤ (th3_hi : ℝ) / U)
    (hraw : (M1Interval.certTerms.map fun tm => termWeight tm * (kR (tm.p : ℝ) (tm.q : ℝ) t ^ (5/2 : ℝ) *
      phi (kV (tm.p : ℝ) (tm.q : ℝ) t * u ^ 2))).sum ≤ (rawN : ℝ) / U)
    (hok : (let kSlab := (2 * th3_hi * rawN + M1Interval.unitM1) / M1Interval.unit
      let lhsPen := (M1Interval.certAlpha * (M1Interval.unit + tl)) / M1Interval.unit
      Nat.ble (kSlab + 1) lhsPen && Nat.ble M1Interval.unit (2 * (lhsPen - kSlab))) = true) :
    t ^ 3 * (1 - m1Alpha * u * (1 + t)) + 2 * t ^ 3 * u * gaussMellinGram m1Widths m1GramC 1 t u ≤
      m1Profile u + t ^ 6 * m1Profile (t * u) := by
  have htlr_pos : 0 < (tl : ℝ) / U := div_pos (by exact_mod_cast htl_pos) U_pos
  have ht_pos : 0 < t := htlr_pos.trans_le ht1
  have hu_pos : 0 < u := by linarith
  dsimp only at hok
  set kSlab := (2 * th3_hi * rawN + M1Interval.unitM1) / M1Interval.unit
  set lhsPen := (M1Interval.certAlpha * (M1Interval.unit + tl)) / M1Interval.unit
  simp only [Bool.and_eq_true] at hok
  obtain ⟨hk_lt_b, h2pen_b⟩ := hok
  have hk_lt : kSlab + 1 ≤ lhsPen := Nat.le_of_ble_eq_true hk_lt_b
  have h2pen : M1Interval.unit ≤ 2 * (lhsPen - kSlab) := Nat.le_of_ble_eq_true h2pen_b
  have hKSlab : 2 * t ^ 3 * (M1Interval.certTerms.map fun tm =>
      termWeight tm * (kR (tm.p : ℝ) (tm.q : ℝ) t ^ (5/2 : ℝ) *
        phi (kV (tm.p : ℝ) (tm.q : ℝ) t * u ^ 2))).sum ≤ (kSlab : ℝ) / U := by
    have h1 : 2 * t ^ 3 * (M1Interval.certTerms.map fun tm =>
        termWeight tm * (kR (tm.p : ℝ) (tm.q : ℝ) t ^ (5/2 : ℝ) *
          phi (kV (tm.p : ℝ) (tm.q : ℝ) t * u ^ 2))).sum ≤
        2 * ((th3_hi : ℝ) / U) * ((rawN : ℝ) / U) := by
      calc _ ≤ 2 * t ^ 3 * ((rawN : ℝ) / U) := mul_le_mul_of_nonneg_left hraw (by positivity)
        _ ≤ 2 * ((th3_hi : ℝ) / U) * ((rawN : ℝ) / U) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hth3 (by norm_num))
              (div_nonneg (Nat.cast_nonneg _) U_pos.le)
    apply h1.trans
    have hL : 2 * ((th3_hi : ℝ) / U) * ((rawN : ℝ) / U) = (((2 * th3_hi : ℕ) : ℝ) / U) * ((rawN : ℝ) / U) := by
      push_cast; ring
    rw [hL]
    exact nat_mul_div_unit_ceil (2 * th3_hi) rawN
  have hPen_le : (lhsPen : ℝ) / U ≤ m1Alpha * (1 + t) := by
    have h1 : (lhsPen : ℝ) / U ≤ m1Alpha * (1 + (tl : ℝ) / U) := by
      rw [← m1Alpha_eq]
      dsimp [lhsPen]
      have h1t : (1 : ℝ) + (tl : ℝ) / U = ((M1Interval.unit + tl : ℕ) : ℝ) / U := by
        push_cast; rw [add_div, div_self U_pos.ne']
      rw [h1t]
      exact nat_mul_div_unit_floor M1Interval.certAlpha (M1Interval.unit + tl)
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by unfold m1Alpha; norm_num))
  have hpen_ge_half : (1 : ℝ) ≤ 2 * (m1Alpha * (1 + t) - (kSlab : ℝ) / U) := by
    have hr : U ≤ 2 * ((lhsPen - kSlab : ℕ) : ℝ) := by exact_mod_cast h2pen
    have hsub : ((lhsPen - kSlab : ℕ) : ℝ) / U = (lhsPen : ℝ) / U - (kSlab : ℝ) / U := by
      rw [Nat.cast_sub (by omega : kSlab ≤ lhsPen), sub_div]
    have h1 : (1 : ℝ) ≤ 2 * ((lhsPen : ℝ) / U - (kSlab : ℝ) / U) := by
      rw [← hsub, ← mul_div_assoc, one_le_div U_pos]; linarith
    linarith
  have hgauss : 2 * t ^ 3 * u * gaussMellinGram m1Widths m1GramC 1 t u ≤ t ^ 3 * u * ((kSlab : ℝ) / U) := by
    rw [gaussMellinGram_factor_t3u ht_pos]
    exact mul_le_mul_of_nonneg_left hKSlab (by positivity)
  have hlhs_le0 : t ^ 3 * (1 - m1Alpha * u * (1 + t)) +
      2 * t ^ 3 * u * gaussMellinGram m1Widths m1GramC 1 t u ≤ 0 := by
    have hdiff_nn : 0 ≤ m1Alpha * (1 + t) - (kSlab : ℝ) / U := by linarith
    have hu_pen : 1 ≤ u * (m1Alpha * (1 + t) - (kSlab : ℝ) / U) :=
      hpen_ge_half.trans (mul_le_mul_of_nonneg_right hu hdiff_nn)
    have h1 : t ^ 3 * (1 - m1Alpha * u * (1 + t)) + t ^ 3 * u * ((kSlab : ℝ) / U) =
        t ^ 3 * (1 - u * (m1Alpha * (1 + t) - (kSlab : ℝ) / U)) := by ring
    have h2 : t ^ 3 * (1 - u * (m1Alpha * (1 + t) - (kSlab : ℝ) / U)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (pow_nonneg ht_pos.le 3) (by linarith)
    linarith [hgauss, h1, h2]
  exact hlhs_le0.trans (add_nonneg (m1Profile_nonneg hu_pos.le)
    (mul_nonneg (pow_nonneg ht_pos.le 6) (m1Profile_nonneg (mul_pos ht_pos hu_pos).le)))

private theorem large_u_tail_slab {tl th : ℕ}
    (hok : M1Interval.largeUTailSlabOK tl th = true)
    {t u : ℝ} (ht1 : (tl : ℝ) / U ≤ t) (ht2 : t ≤ (th : ℝ) / U) (hu : 2 ≤ u) :
    t ^ 3 * (1 - m1Alpha * u * (1 + t)) + 2 * t ^ 3 * u * gaussMellinGram m1Widths m1GramC 1 t u ≤
      m1Profile u + t ^ 6 * m1Profile (t * u) := by
  unfold M1Interval.largeUTailSlabOK at hok
  split at hok
  · cases hok
  rename_i hvalid
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or] at hvalid
  have htl_pos : 0 < tl := Nat.le_of_ble_eq_true (by cases h : Nat.ble 1 tl <;> simp_all)
  have ht_pos : 0 < t := (div_pos (by exact_mod_cast htl_pos) U_pos).trans_le ht1
  have htl2 : NHas ⟨(tl * tl) / M1Interval.unit, (tl * tl + M1Interval.unitM1) / M1Interval.unit⟩ (((tl : ℝ) / U) ^ 2) := by
    rw [sq]; have hprod := nhas_mul (nhas_pt tl) (nhas_pt tl); exact hprod
  have hth3 : t ^ 3 ≤ (((((th * th + M1Interval.unitM1) / M1Interval.unit) * th + M1Interval.unitM1) / M1Interval.unit : ℕ) : ℝ) / U := by
    have hth2 : NHas ⟨(th * th) / M1Interval.unit, (th * th + M1Interval.unitM1) / M1Interval.unit⟩ (((th : ℝ) / U) ^ 2) := by
      rw [sq]; have hprod := nhas_mul (nhas_pt th) (nhas_pt th); exact hprod
    have hth3_b := nhas_mul hth2 (nhas_pt th)
    have hpow : t ^ 3 ≤ ((th : ℝ) / U) ^ 3 := pow_le_pow_left₀ ht_pos.le ht2 3
    have : ((th : ℝ) / U) ^ 3 ≤ (((((th * th + M1Interval.unitM1) / M1Interval.unit) * th + M1Interval.unitM1) / M1Interval.unit : ℕ) : ℝ) / U := by
      rw [pow_succ]; exact (le_div_iff₀ U_pos).2 hth3_b.2
    exact hpow.trans this
  have hterms_ge1 : ∀ tm ∈ M1Interval.certTerms, 1 ≤ tm.p ∧ 1 ≤ tm.q := by decide
  have hraw := large_u_tail_term_bd htl_pos ht1 hu htl2 M1Interval.certTerms hterms_ge1
  exact large_u_tail_finish htl_pos ht1 hu hth3 hraw hok

/-! ## Section 7: Full 2D Reduced Inequality and Universal All-Density Theorems -/

private theorem slab_all_u {tl th : ℕ} {trees : List (ℕ × ℕ × M1Interval.Tree)}
    (htail : M1Interval.largeUTailSlabOK tl th = true)
    (hcov : M1Interval.uSegmentsOK 0 trees = true)
    (hchk : M1Interval.checkSegTrees tl th trees = true)
    {t u : ℝ} (ht1 : (tl : ℝ) / U ≤ t) (ht2 : t ≤ (th : ℝ) / U) (hu : 0 < u) :
    t ^ 3 * (1 - m1Alpha * u * (1 + t)) + 2 * t ^ 3 * u * gaussMellinGram m1Widths m1GramC 1 t u ≤
      m1Profile u + t ^ 6 * m1Profile (t * u) := by
  rcases lt_or_ge u 2 with hlt2 | hge2
  · exact checkSegTrees_sound 0 trees hcov hchk ht1 ht2 (by simp [hu.le]) hlt2
  · exact large_u_tail_slab htail ht1 ht2 hge2

/-- Kernel-verified 2D Gaussian-Mellin certificate inequality on `(0, 1] × (0, ∞)`. -/
theorem m1_certified_reduced (θ : ℝ) (hθ : θ ∈ Set.Ioc (0:ℝ) 1) (u : ℝ) (hu : 0 < u) :
    2 * θ ^ 3 * (1 / (2 * u) + gaussMellinGram m1Widths m1GramC 1 θ u - m1Alpha / 2 * (1 + θ)) ≤
      m1Majorant u + θ ^ 7 * m1Majorant (θ * u) := by
  suffices hmul : θ ^ 3 * (1 - m1Alpha * u * (1 + θ)) +
      2 * θ ^ 3 * u * gaussMellinGram m1Widths m1GramC 1 θ u ≤
      m1Profile u + θ ^ 6 * m1Profile (θ * u) by
    unfold m1Majorant
    apply le_of_mul_le_mul_right _ hu
    have hL : 2 * θ ^ 3 * (1 / (2 * u) + gaussMellinGram m1Widths m1GramC 1 θ u - m1Alpha / 2 * (1 + θ)) * u =
        θ ^ 3 * (1 - m1Alpha * u * (1 + θ)) + 2 * θ ^ 3 * u * gaussMellinGram m1Widths m1GramC 1 θ u := by
      field_simp [hu.ne']; ring
    have hR : (m1Profile u / u + θ ^ 7 * (m1Profile (θ * u) / (θ * u))) * u =
        m1Profile u + θ ^ 6 * m1Profile (θ * u) := by
      field_simp [hu.ne', hθ.1.ne']
    linarith
  by_cases h0 : θ ≤ 1 / 32
  · exact small_theta_tail hθ.1 h0 hu
  by_cases h1 : θ ≤ (M1Interval.slab0Th : ℝ) / U
  · exact slab_all_u M1Interval.slab0_tail_ok M1Interval.slab0_cover_ok M1Interval.slab0_boxes_ok
      (by have h := (by norm_num [M1Interval.slab0Tl, U, M1Interval.unit] : (M1Interval.slab0Tl : ℝ) / U = 1 / 32); linarith)
      h1 hu
  by_cases h2 : θ ≤ (M1Interval.slab1Th : ℝ) / U
  · exact slab_all_u M1Interval.slab1_tail_ok M1Interval.slab1_cover_ok M1Interval.slab1_boxes_ok
      (by have : M1Interval.slab1Tl = M1Interval.slab0Th := rfl; rw [this]; exact le_of_not_ge h1) h2 hu
  by_cases h3 : θ ≤ (M1Interval.slab2Th : ℝ) / U
  · exact slab_all_u M1Interval.slab2_tail_ok M1Interval.slab2_cover_ok M1Interval.slab2_boxes_ok
      (by have : M1Interval.slab2Tl = M1Interval.slab1Th := rfl; rw [this]; exact le_of_not_ge h2) h3 hu
  by_cases h4 : θ ≤ (M1Interval.slab3Th : ℝ) / U
  · exact slab_all_u M1Interval.slab3_tail_ok M1Interval.slab3_cover_ok M1Interval.slab3_boxes_ok
      (by have : M1Interval.slab3Tl = M1Interval.slab2Th := rfl; rw [this]; exact le_of_not_ge h3) h4 hu
  by_cases h5 : θ ≤ (M1Interval.slab4Th : ℝ) / U
  · exact slab_all_u M1Interval.slab4_tail_ok M1Interval.slab4_cover_ok M1Interval.slab4_boxes_ok
      (by have : M1Interval.slab4Tl = M1Interval.slab3Th := rfl; rw [this]; exact le_of_not_ge h4) h5 hu
  by_cases h6 : θ ≤ (M1Interval.slab5Th : ℝ) / U
  · exact slab_all_u M1Interval.slab5_tail_ok M1Interval.slab5_cover_ok M1Interval.slab5_boxes_ok
      (by have : M1Interval.slab5Tl = M1Interval.slab4Th := rfl; rw [this]; exact le_of_not_ge h5) h6 hu
  by_cases h7 : θ ≤ (M1Interval.slab6Th : ℝ) / U
  · exact slab_all_u M1Interval.slab6_tail_ok M1Interval.slab6_cover_ok M1Interval.slab6_boxes_ok
      (by have : M1Interval.slab6Tl = M1Interval.slab5Th := rfl; rw [this]; exact le_of_not_ge h6) h7 hu
  by_cases h8 : θ ≤ (M1Interval.slab7Th : ℝ) / U
  · exact slab_all_u M1Interval.slab7_tail_ok M1Interval.slab7_cover_ok M1Interval.slab7_boxes_ok
      (by have : M1Interval.slab7Tl = M1Interval.slab6Th := rfl; rw [this]; exact le_of_not_ge h7) h8 hu
  exact slab_all_u M1Interval.slab8_tail_ok M1Interval.slab8_cover_ok M1Interval.slab8_boxes_ok
    (by have : M1Interval.slab8Tl = M1Interval.slab7Th := rfl; rw [this]; exact le_of_not_ge h8)
    (by have h := (by norm_num [M1Interval.slab8Th, U, M1Interval.unit] : (M1Interval.slab8Th : ℝ) / U = 1); linarith [hθ.2]) hu

/-- **Headline Real-Valued Theorem (All-Density, Arbitrary `N`)**:
For every finite-rank reduced density matrix `γ` with integrable `ρ^(4/3)`,
`exchangeMagnitude γ ≤ (1188 / 1000) * ∫ ρ^(4/3)` (strictly below `1.19`, `1.20`,
Ye Li's `1.2097`, and Lewin–Lieb–Seiringer's `1.2490`). -/
theorem m1_certified_all_density_bound_of_integrable {N : ℕ} (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4/3 : ℝ)) :
    exchangeMagnitude γ ≤ (1188 / 1000 : ℝ) * ∫ x, density γ x ^ (4/3 : ℝ) := by
  have h := m1_gaussian_mellin_all_density_bound_of_integrable γ hρ
    (show 0 < m1Alpha by norm_num [m1Alpha]) m1Widths m1Widths_pos m1GramC
    m1Majorant m1Majorant_nonneg m1Majorant_moment.1 m1_certified_reduced
  exact h.trans (mul_le_mul_of_nonneg_right m1_certified_constant_le_1188
    (integral_nonneg fun x => Real.rpow_nonneg (density_nonneg γ x) _))

/-- Convenience corollary with clean constant `119 / 100 = 1.19`. -/
theorem m1_certified_all_density_bound_119_of_integrable {N : ℕ} (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4/3 : ℝ)) :
    exchangeMagnitude γ ≤ (119 / 100 : ℝ) * ∫ x, density γ x ^ (4/3 : ℝ) :=
  (m1_certified_all_density_bound_of_integrable γ hρ).trans
    (mul_le_mul_of_nonneg_right (by norm_num)
      (integral_nonneg fun x => Real.rpow_nonneg (density_nonneg γ x) _))

/-- Strict improvement below `120 / 100 = 1.20` whenever the density moment is positive. -/
theorem m1_certified_all_density_bound_lt_120_of_integrable {N : ℕ} (γ : FiniteRankRDM N)
    (hρ : Integrable fun x => density γ x ^ (4/3 : ℝ))
    (hpos : 0 < ∫ x, density γ x ^ (4/3 : ℝ)) :
    exchangeMagnitude γ < (120 / 100 : ℝ) * ∫ x, density γ x ^ (4/3 : ℝ) :=
  (m1_certified_all_density_bound_of_integrable γ hρ).trans_lt
    (mul_lt_mul_of_pos_right (by norm_num) hpos)

/-- **Headline Unconditional `ENNReal` Theorem (All-Density, Arbitrary `N`, ZERO extra hypotheses)**:
For EVERY `γ : FiniteRankRDM N`, with NO extra integrability hypotheses,
`extendedExchangeMagnitude γ ≤ ENNReal.ofReal (1188 / 1000) * extendedDensityMoment γ`. -/
theorem m1_certified_all_density_bound_ennreal {N : ℕ} (γ : FiniteRankRDM N) :
    extendedExchangeMagnitude γ ≤ ENNReal.ofReal (1188 / 1000 : ℝ) * extendedDensityMoment γ := by
  have h := m1_gaussian_mellin_all_density_bound_ennreal γ
    (show 0 < m1Alpha by norm_num [m1Alpha]) m1Widths m1Widths_pos m1GramC
    m1Majorant m1Majorant_nonneg m1Majorant_moment.1 m1_certified_reduced
  exact h.trans (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal m1_certified_constant_le_1188) zero_le)

/-- Unconditional `ENNReal` corollary with constant `119 / 100 = 1.19`. -/
theorem m1_certified_all_density_bound_119_ennreal {N : ℕ} (γ : FiniteRankRDM N) :
    extendedExchangeMagnitude γ ≤ ENNReal.ofReal (119 / 100 : ℝ) * extendedDensityMoment γ :=
  (m1_certified_all_density_bound_ennreal γ).trans
    (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by norm_num)) zero_le)

/-- Exact strict comparisons beating `1.19`, `1.20`, Ye Li (`1.2097`), and Lewin–Lieb–Seiringer (`1.2490`). -/
theorem m1_certified_constant_beats_benchmarks :
    (1188 / 1000 : ℝ) < 119 / 100 ∧
    (1188 / 1000 : ℝ) < 120 / 100 ∧
    (1188 / 1000 : ℝ) < 12097 / 10000 ∧
    (1188 / 1000 : ℝ) < 1249 / 1000 := by
  norm_num

end PerdewSunSchurPSD
