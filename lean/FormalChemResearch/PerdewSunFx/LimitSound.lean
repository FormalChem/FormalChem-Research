module

public import FormalChemResearch.PerdewSunFx.GridLimit

public section
namespace FormalChemResearch.PerdewSunFx.D128

open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option exponentiation.threshold 4096

namespace Blocks
open Axis Partition

@[expose] def room (p q : Edge) (inv : Bool) (m : ℕ) :=
  let a := if inv then q.2 else 2^40
  let b := if inv then 2^40 else q.1
  let z : ℤ := 2^44 + m - 2^81 + 220
  decide (p.1 ≤ 2^40 ∧ p.1 ≤ p.2 ∧ q.1 ≤ q.2 ∧
    3*(a:ℤ)*(2^80-(p.1:ℤ)^2)*z ≤ 2*b*2^80*2^44)

private theorem ends {e : Edge} (he : e.1 ≤ e.2) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    e.1/2^40 ≤ interpolate e x ∧ interpolate e x ≤ e.2/2^40 := by
  have h : (e.1:ℝ) ≤ e.2 := by exact_mod_cast he
  unfold interpolate
  constructor <;> apply div_le_div_of_nonneg_right _ (by positivity)
  · linarith only [mul_le_mul_of_nonneg_left h hx.1]
  · linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hx.2)]

private theorem from_integer (a b r m : ℝ)
    (h : 3*a*(2^80-r^2)*(2^44+m-2^81+220) ≤ 2*b*2^80*2^44) :
    a/2^40*(1-(r/2^40)^2)*(1+(m-2^81)/2^44+220/2^44) ≤ 2*(b/2^40)/3 := by
  linear_combination h / (3*2^164)

private theorem int_cast (a b r m : ℕ)
    (h : 3*(a:ℤ)*(2^80-(r:ℤ)^2)*(2^44+(m:ℤ)-2^81+220) ≤ 2*b*2^80*2^44) :
    (a:ℝ)/2^40*(1-((r:ℝ)/2^40)^2)*(1+((m:ℝ)-2^81)/2^44+220/2^44) ≤ 2*((b:ℝ)/2^40)/3 :=
  by
    have h₀ := (Int.cast_le (R:=ℝ)).mpr h
    push_cast at h₀
    apply from_integer
    norm_num
    exact h₀

private theorem scaled (p : ℕ) (b : Bool) :
    (((if b then p else 2^40:ℕ):ℝ)/2^40) = if b then (p:ℝ)/2^40 else 1 := by
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,Nat.cast_pow,Nat.cast_ofNat]
    exact div_self (by positivity)
  · rfl

theorem room_bound {p q : Edge} {inv : Bool} {m : ℕ} (h : room p q inv m = true)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    {z : ℝ} (hz : z ≤ (m:ℝ)-2^81) :
    let r := interpolate p x
    let u := interpolate q y
    r ∈ Set.Ico 0 1 → 0 < u →
    0 ≤ 2*(if inv then 1 else u)/3 -
      (if inv then u else 1)*(1-r)*(1+r)*(1+z/2^44+220/2^44) := by
  simp only [room,decide_eq_true_eq] at h
  obtain ⟨_,hp,hq,he⟩ := h
  have H := int_cast (if inv then q.2 else 2^40) (if inv then 2^40 else q.1) p.1 m he
  rw [scaled] at H
  have hb₀ : (↑(if inv then 2^40 else q.1:ℕ):ℝ)/2^40 = if inv then 1 else (q.1:ℝ)/2^40 := by
    cases inv
    · rfl
    · exact scaled q.1 false
  rw [hb₀] at H
  intro r u hr hu
  let d : ℝ := if inv then (q.2:ℝ)/2^40 else 1
  let b : ℝ := if inv then 1 else q.1/2^40
  have hd : (if inv then u else 1) ≤ d := by
    unfold d; split; exact (ends hq hy).2; exact le_rfl
  have hb : b ≤ (if inv then 1 else u) := by
    unfold b; split; exact le_rfl; exact (ends hq hy).1
  have hn : 0 < (if inv then u else 1) := by split <;> positivity
  have hr' : 0 ≤ (1-r)*(1+r) :=
    mul_nonneg (sub_nonneg.mpr hr.2.le) (by linarith [hr.1])
  have ha : (1-r)*(1+r) ≤ 1-((p.1:ℝ)/2^40)^2 := by
    have he : (p.1:ℝ)/2^40 ≤ r := (ends hp hx).1
    nlinarith only [pow_le_pow_left₀ (by positivity) he 2]
  rw [sub_nonneg]
  by_cases hc : 1+z/2^44+220/2^44 ≤ 0
  · rw [mul_assoc (if inv then u else 1)]
    exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hn.le hr') hc).trans
      (by split <;> positivity)
  rw [mul_assoc (if inv then u else 1)]
  have hm : 1+z/2^44+220/2^44 ≤ 1+((m:ℝ)-2^81)/2^44+220/2^44 := by linarith only [hz]
  exact (mul_le_mul (mul_le_mul hd ha hr' (hn.le.trans hd)) hm
    (le_of_not_ge hc) (mul_nonneg (hn.le.trans hd) (hr'.trans ha))).trans
      (H.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num)) (by norm_num)))

theorem root_limit {p q : Edge} {inv : Bool} {xs ys : List ℤ} {m : ℕ}
    (hx : Correct 130 false (radialPanel p) xs)
    (hy : Correct 130 true (pre (columns inv q)) ys)
    (ok : under m xs ys = true) (hm : room p q inv m = true) :
    signAt inv (root p q) (baseGrid p q inv (gridEntry p q inv)) := by
  intro x h₁ y h₂
  have he (e : Edge) (t : ℝ) : place (e.1/2^40) (e.2/2^40) t = interpolate e t := by
    unfold place interpolate;ring
  dsimp only [root]
  rw [he,he,grid_formula]
  intro hr hu _
  apply add_nonneg (mul_nonneg scale_positive.le
    (room_bound hm h₁ h₂ (grid_cap hx hy ok h₁ h₂) hr hu.1))
  have hw : 0 < (if inv then (interpolate q y)⁻¹ else interpolate q y) := by
    have := hu.1;split <;> positivity
  apply mul_nonneg scale_positive.le
  apply mul_nonneg _ (payment_nonnegative hr hw)
  have hp := sub_pos.mpr hr.2
  have hq : 0 < 1+interpolate p x := by linarith [hr.1]
  have := hu.1
  split <;> positivity

end Blocks
end FormalChemResearch.PerdewSunFx.D128
