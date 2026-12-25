module

public import FormalChemResearch.RefinedBMV.Phase

public section
namespace FormalChemResearch.RefinedBMV

theorem orbit_nonnegative_phase {w : Weight} (hw : ∀ i, 0 ≤ w i) {x y z p q r t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (ht : 0 ≤ t) : 0 ≤ orbit w x y z p q r t := by
  unfold orbit
  have h014 := hw 014
  have h023 := hw 023
  have h032 := hw 032
  have h041 := hw 041
  have h104 := hw 104
  have h113 := hw 113
  have h122 := hw 122
  have h131 := hw 131
  have h140 := hw 140
  have h203 := hw 203
  have h212 := hw 212
  have h221 := hw 221
  have h230 := hw 230
  have h302 := hw 302
  have h311 := hw 311
  have h320 := hw 320
  have h401 := hw 401
  have h410 := hw 410
  positivity

set_option maxHeartbeats 3000000 in
theorem orbit_of_charts {w : Weight} (hw : ∀ i, 0 ≤ w i) {g : Gaps}
    (cert : ∀ q i, ChartBound g w q i) {x y z p q r t : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hP : p ≤ y*z) (hQ : q ≤ x*z) (hR : r ≤ x*y)
    (ht : t^2 ≤ p*q*r) (det : x*p+y*q+z*r ≤ x*y*z+2*t) :
    0 ≤ orbit w x y z p q r t := by
  rcases le_or_gt 0 t with ht0 | ht0
  · exact orbit_nonnegative_phase hw hx hy hz hp hq hr ht0
  have ht2 : 0 < t^2 := sq_pos_of_ne_zero ht0.ne
  have hp' : 0 < p := hp.lt_of_ne fun h => by rw [← h,zero_mul,zero_mul] at ht; linarith
  have hq' : 0 < q := hq.lt_of_ne fun h => by rw [← h,mul_zero,zero_mul] at ht; linarith
  have hr' : 0 < r := hr.lt_of_ne fun h => by rw [← h,mul_zero] at ht; linarith
  let L := p*q*r/t^2
  let a := -t/p
  let b := -t/q
  let c := -t/r
  have ha : 0 < a := div_pos (neg_pos.mpr ht0) hp'
  have hb : 0 < b := div_pos (neg_pos.mpr ht0) hq'
  have hc : 0 < c := div_pos (neg_pos.mpr ht0) hr'
  have hL : 1 ≤ L := (one_le_div ht2).mpr ht
  have tn := ht0.ne
  have ep : L*b*c = p := by unfold L b c; field_simp
  have eq : L*a*c = q := by unfold L a c; field_simp
  have er : L*a*b = r := by unfold L a b; field_simp
  have et : -L*a*b*c = t := by unfold L a b c; field_simp
  have bp : b*c ≤ p := by nlinarith only [ep,mul_nonneg (sub_nonneg.mpr hL) (mul_pos hb hc).le]
  have bq : a*c ≤ q := by nlinarith only [eq,mul_nonneg (sub_nonneg.mpr hL) (mul_pos ha hc).le]
  have br : a*b ≤ r := by nlinarith only [er,mul_nonneg (sub_nonneg.mpr hL) (mul_pos ha hb).le]
  have bt : a*b*c ≤ -t := by
    nlinarith only [et,mul_nonneg (sub_nonneg.mpr hL) (mul_pos (mul_pos ha hb) hc).le]
  have rd : x*b*c+y*a*c+z*a*b+2*a*b*c ≤ x*y*z := by
    linarith only [det,bt,mul_le_mul_of_nonneg_left bp hx,mul_le_mul_of_nonneg_left bq hy,
      mul_le_mul_of_nonneg_left br hz]
  have base := real_slice hw (rows_of_charts cert) hx hy hz ha hb hc rd
  have bonus' := bonus_nonneg hw hx hy hz ha.le hb.le hc.le (bp.trans hP) (bq.trans hQ)
    (br.trans hR)
  rw [← ep,← eq,← er,← et,phase_identity]
  exact add_nonneg (mul_nonneg (by linarith) base)
    (mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hL)) bonus')

end FormalChemResearch.RefinedBMV
