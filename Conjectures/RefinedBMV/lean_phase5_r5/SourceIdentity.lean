import AffineReplay
import AffineRow311
import AffineRow221
import AffineRow212
import AffineRow113_1_8_212
import AffineRow113_1_014
import AffineRow122_1_212
import AffineRow122_3_2_032
import AffineRow131_2_3_221
import AffineRow131_6_041
import StrictAlgebra

namespace RefinedBMV.Phase5R5
open Phase5R3 Phase5R3.Mirror
noncomputable section

def gain (n : ℕ) (x : ℝ) := (x^4-1)*(x^n)^2/x^4

def rowScale (n : ℕ) (r x y : ℝ) (i j k : ℕ) :=
  (6*((compositions n 4).card : ℝ)/r^n)^4 *
    (x^4-1)^i * ((x*y)^4-1)^j * (y^4-1)^k

theorem rowScale_pos (n : ℕ) {r x y : ℝ} (hr : 0 < r) (hx : 1 < x) (hy : 1 < y)
    (i j k : ℕ) : 0 < rowScale n r x y i j k := by
  have h₁ := sub_pos.mpr (one_lt_pow₀ hx (by decide : (4:ℕ) ≠ 0))
  have h₂ := sub_pos.mpr (one_lt_pow₀ (one_lt_mul_of_lt_of_le hx hy.le) (by decide : (4:ℕ) ≠ 0))
  have h₃ := sub_pos.mpr (one_lt_pow₀ hy (by decide : (4:ℕ) ≠ 0))
  have hc := lt_of_le_of_ne (Nat.cast_nonneg (α := ℝ) (compositions n 4).card)
    (compositions_card_ne_zero n 4 (by decide)).symm
  unfold rowScale
  positivity

/-- The pole expansion at the actual nine payloads. Each triple lists the
powers of the three positive gaps after clearing the common denominator. -/
def SourceIdentity (n : ℕ) : Prop :=
  ∀ (a : V) (t u : ℝ), 0 < a 0 → 0 < t → 0 < u →
    a 1 = a 0 * Real.exp t ^ 4 →
    a 2 = a 0 * (Real.exp t * Real.exp u)^4 →
    let x := Real.exp t
    let y := Real.exp u
    let M := (n:ℝ)-1
    let D := rowScale n (a 0) x y
    let W := slots n a
    let g := gain n x
    let h := gain n (x*y)
    let k := (x^n)^2 * gain n y
    row311.value M t u = D 8 4 4 * q311 W ∧
    row221.value M t u = D 7 7 4 * q221 W ∧
    row212.value M t u = D 7 4 7 * q212 W ∧
    row113_1_8_212.value M t u = D 7 4 8 * (8*q113 W*g + q212 W*k) ∧
    row113_1_014.value M t u = D 4 4 9 * (q113 W*k + q014 W*g) ∧
    row122_1_212.value M t u = D 7 7 7 * (q122 W*g + q212 W*h) ∧
    row122_3_2_032.value M t u = D 4 8 7 * (2*q122 W*h + 3*q032 W*g) ∧
    row131_2_3_221.value M t u = D 7 8 4 * (3*q131 W*g + 2*q221 W*h) ∧
    row131_6_041.value M t u = D 4 9 4 * (q131 W*h + 6*q041 W*g)

def AllCertified : Prop :=
  Certified row311 ∧ Certified row221 ∧ Certified row212 ∧
  Certified row113_1_8_212 ∧ Certified row113_1_014 ∧
  Certified row122_1_212 ∧ Certified row122_3_2_032 ∧
  Certified row131_2_3_221 ∧ Certified row131_6_041

theorem gain_pos (n : ℕ) {x : ℝ} (hx : 1 < x) : 0 < gain n x := by
  have hx' : 0 < x := by linarith
  have hg : 0 < x^4-1 := sub_pos.mpr (one_lt_pow₀ hx (by decide))
  unfold gain; positivity

private theorem log_gap {a b : ℝ} (ha : 0 < a) (h : a < b) :
    ∃ s : ℝ, 0 < s ∧ b = a * Real.exp s ^ 4 := by
  have h1 := (one_lt_div ha).mpr h
  refine ⟨Real.log (b/a)/4, div_pos (Real.log_pos h1) (by norm_num), ?_⟩
  rw [← Real.exp_nat_mul, show ((4:ℕ):ℝ) * (Real.log (b/a)/4) = Real.log (b/a) by
    norm_num; ring, Real.exp_log (by linarith), mul_div_cancel₀ _ ha.ne']

theorem sorted_of_source {n : ℕ} (hn : 1 ≤ n) (hid : SourceIdentity n)
    (hcert : AllCertified) : SortedRows n := by
  intro a ha h01 h12
  obtain ⟨t,ht,he⟩ := log_gap (ha 0) h01
  obtain ⟨u,hu,hf⟩ := log_gap (ha 1) h12
  have hf' : a 2 = a 0 * (Real.exp t * Real.exp u)^4 := by rw [hf,he,mul_pow,mul_assoc]
  have hx := Real.one_lt_exp_iff.mpr ht
  have hy := Real.one_lt_exp_iff.mpr hu
  have hM : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hn)
  have hscale := rowScale_pos n (ha 0) hx hy
  have lift (s : AffineSource) (hs : Certified s) {i j k : ℕ} {v : ℝ}
      (e : s.value ((n:ℝ)-1) t u = rowScale n (a 0) (Real.exp t) (Real.exp u) i j k * v) :
      0 ≤ v := by
    apply nonneg_of_mul_nonneg_right _ (hscale i j k)
    rw [← e]; exact surface_sound hs hM ht.le hu.le
  obtain ⟨e₁,e₂,e₃,e₄,e₅,e₆,e₇,e₈,e₉⟩ := hid a t u (ha 0) ht hu he hf'
  obtain ⟨c₁,c₂,c₃,c₄,c₅,c₆,c₇,c₈,c₉⟩ := hcert
  refine ⟨_,_,_,gain_pos n hx,gain_pos n (one_lt_mul_of_lt_of_le hx hy.le),
    mul_pos (sq_pos_of_pos (pow_pos (Real.exp_pos t) n)) (gain_pos n hy), ?_⟩
  exact ⟨lift _ c₁ e₁, lift _ c₂ e₂, lift _ c₃ e₃, lift _ c₄ e₄, lift _ c₅ e₅,
    lift _ c₆ e₆, lift _ c₇ e₇, lift _ c₈ e₈, lift _ c₉ e₉⟩

end
end RefinedBMV.Phase5R5
