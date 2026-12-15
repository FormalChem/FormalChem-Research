import Simplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace RefinedBMV.Phase7H
noncomputable section
set_option maxHeartbeats 4000000

theorem orbit_nonneg {w : Weights} (hw : w.Nonneg) {x y z a b c t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    0 ≤ orbitSum w x y z a b c t := by
  obtain ⟨h014, h023, h032, h041, h104, h113, h122, h131, h140, h203, h212, h221, h230, h302, h311, h320, h401, h410⟩ := hw
  unfold orbitSum
  positivity

def bonus (w : Weights) (x y z a b c : ℝ) : ℝ :=
  w.w023*(z*c^2*b^2) +
  w.w032*(y*b^2*c^2) +
  w.w113*(2*z*c^2*a*b) +
  w.w122*(a*b*c*(y*c+z*b-2*b*c)) +
  w.w131*(2*y*b^2*a*c) +
  w.w203*(z*c^2*a^2) +
  w.w212*(a*b*c*(x*c+z*a-2*a*c)) +
  w.w221*(a*b*c*(x*b+y*a-2*a*b)) +
  w.w230*(y*b^2*a^2) +
  w.w302*(x*a^2*c^2) +
  w.w311*(2*x*a^2*b*c) +
  w.w320*(x*a^2*b^2)

theorem comparison_identity (w : Weights) (x y z a b c L : ℝ) :
    orbitSum w x y z (L*b*c) (L*a*c) (L*a*b) (-(L*a*b*c)) =
    L * orbitSum w x y z (b*c) (a*c) (a*b) (-(a*b*c)) +
      L * (L-1) * bonus w x y z a b c := by
  unfold orbitSum bonus
  ring

private theorem pair_amgm {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 < a) (hb : 0 < b) (h : a*b ≤ x*y) :
    0 ≤ x*b+y*a-2*a*b := by
  have h1 : 0 ≤ x*b+y*a := by positivity
  have h2 : (2*a*b)^2 ≤ (x*b+y*a)^2 := by
    nlinarith only [sq_nonneg (x*b-y*a), mul_le_mul_of_nonneg_right h (mul_pos ha hb).le]
  exact sub_nonneg.mpr (le_of_sq_le_sq h2 h1)

theorem bonus_nonneg {w : Weights} (hw : w.Nonneg) {x y z a b c : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h0 : b*c ≤ y*z) (h1 : a*c ≤ x*z) (h2 : a*b ≤ x*y) :
    0 ≤ bonus w x y z a b c := by
  have e0 := pair_amgm hy hz hb hc h0
  have e1 := pair_amgm hx hz ha hc h1
  have e2 := pair_amgm hx hy ha hb h2
  obtain ⟨h014, h023, h032, h041, h104, h113, h122, h131, h140, h203, h212, h221, h230, h302, h311, h320, h401, h410⟩ := hw
  unfold bonus
  positivity

theorem orbit_of_rows {w : Weights} (hw : w.Nonneg) (hr : Rows w) {x y z p q r t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr' : 0 ≤ r)
    (hp' : p ≤ y*z) (hq' : q ≤ x*z) (hr'' : r ≤ x*y)
    (hdet : x*p+y*q+z*r ≤ x*y*z+2*t) (ht : t^2 ≤ p*q*r) :
    0 ≤ orbitSum w x y z p q r t := by
  rcases le_or_gt 0 t with h | h
  · exact orbit_nonneg hw hx hy hz hp hq hr' h
  have hn := neg_pos.mpr h
  have hsq := sq_pos_of_ne_zero h.ne
  have hprod := hsq.trans_le ht
  have hp0 := pos_of_mul_pos_left (pos_of_mul_pos_left hprod hr') hq
  have hq0 := pos_of_mul_pos_right (pos_of_mul_pos_left hprod hr') hp
  have hr0 := pos_of_mul_pos_right hprod (mul_nonneg hp hq)
  let L := p*q*r / t^2
  let a := -t/p
  let b := -t/q
  let c := -t/r
  have hL : 1 ≤ L := (one_le_div hsq).mpr ht
  have ha : 0 < a := div_pos hn hp0
  have hb : 0 < b := div_pos hn hq0
  have hc : 0 < c := div_pos hn hr0
  have ht0 := h.ne
  have ep : L*b*c = p := by unfold L b c; field_simp
  have eq : L*a*c = q := by unfold L a c; field_simp
  have er : L*a*b = r := by unfold L a b; field_simp
  have et : -(L*a*b*c) = t := by unfold L a b c; field_simp
  have h0 : b*c ≤ p := by rw [← ep, mul_assoc]; exact le_mul_of_one_le_left (by positivity) hL
  have h1 : a*c ≤ q := by rw [← eq, mul_assoc]; exact le_mul_of_one_le_left (by positivity) hL
  have h2 : a*b ≤ r := by rw [← er, mul_assoc]; exact le_mul_of_one_le_left (by positivity) hL
  have hd : x*b*c+y*a*c+z*a*b+2*a*b*c ≤ x*y*z := by
    have h3 : a*b*c ≤ -t := by
      rw [← et, neg_neg, mul_assoc L a b, mul_assoc L]
      exact le_mul_of_one_le_left (by positivity) hL
    linarith only [hdet, mul_le_mul_of_nonneg_left h0 hx,
      mul_le_mul_of_nonneg_left h1 hy, mul_le_mul_of_nonneg_left h2 hz, h3]
  have hreal := real_comparison hw hr hx hy hz ha hb hc hd
  have hbonus := bonus_nonneg hw hx hy hz ha hb hc (h0.trans hp') (h1.trans hq') (h2.trans hr'')
  rw [← ep, ← eq, ← er, ← et, comparison_identity]
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  exact add_nonneg (mul_nonneg hL0 hreal) (mul_nonneg (mul_nonneg hL0 (sub_nonneg.mpr hL)) hbonus)

end
end RefinedBMV.Phase7H
