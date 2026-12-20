import Stage7CClosure.AdaptiveDivided

noncomputable section
namespace Stage7C.Adaptive
open Signed Factored Full PerdewSunSchurPSD PerdewSunSchurPSD6 General
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {a b c d : ℕ} {t u : ℝ}

theorem frac_mono (i j : YI) {s x : ℝ} (h : s ≤ x) (hs : 0 ≤ s) :
    rateY j*s/(rateY i+rateY j*s) ≤ rateY j*x/(rateY i+rateY j*x) := by
  have ha : 0 < rateY i := certificate.y_pos i
  have hb : 0 < rateY j := certificate.y_pos j
  have hx := hs.trans h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ rateY i*rateY j by positivity)]

theorem arg_left (i : YI) (c : ℕ) :
    Adaptive.number (yN i.val*unit*c) = rateY i * Dyad.pos c := by
  norm_num [Adaptive.number,rateY,Dyad.pos,unit]
  ring

theorem arg_right (i : YI) (a c : ℕ) :
    Adaptive.number (yN i.val*a*c) = rateY i * val a * Dyad.pos c := by
  norm_num [Adaptive.number,rateY,Dyad.pos,val,unit]
  ring

theorem hull_has {A B : Range} {x y z : ℝ} (hx : Has A x) (hy : Has B y)
    (h : x ≤ z) (g : z ≤ y) : Has (hull A B) z := ⟨hx.1.trans h,g.trans hy.2⟩

theorem pair_has (i j : YI) (ht : val a < t) (ht' : t ≤ val b)
    (hc : Dyad.pos c < u) (hd : u ≤ Dyad.pos d) :
    Has (hull (fracAt a i.val j.val) (fracAt b i.val j.val)) (rateY j*t/(rateY i+rateY j*t)) ∧
    Has (hull (pointPair b d i.val j.val) (pointPair a c i.val j.val))
      (General.quotient (rateY i) (rateY j*t) u) := by
  have ha : 0 ≤ val a := div_nonneg (by positivity) upos.le
  have ht0 := ha.trans_lt ht
  have hv : 0 ≤ Dyad.pos c := by unfold Dyad.pos; positivity
  have hu := hv.trans_lt hc
  have hi : 0 < rateY i := certificate.y_pos i
  have hj : 0 < rateY j := certificate.y_pos j
  have hl := gap_has (yN i.val*unit*c) (yN j.val*a*c)
  have hr := gap_has (yN i.val*unit*d) (yN j.val*b*d)
  rw [arg_left i c,arg_right j a c] at hl
  rw [arg_left i d,arg_right j b d] at hr
  rw [← gap_eq _ _ hu]
  unfold pointPair
  refine ⟨hull_has (fraction i j a) (fraction i j b) (frac_mono i j ht.le ha)
    (frac_mono i j ht' ht0.le),hull_has hr hl ?_ ?_⟩
  · exact gap_anti (mul_le_mul_of_nonneg_left hd hi.le)
      (mul_le_mul (mul_le_mul_of_nonneg_left ht' hj.le) hd hu.le (mul_nonneg hj.le (ht0.le.trans ht')))
  · exact gap_anti (mul_le_mul_of_nonneg_left hc.le hi.le)
      (mul_le_mul (mul_le_mul_of_nonneg_left ht.le hj.le) hc.le hv (by positivity))

theorem unit_gap {x : ℝ} (hx : 0 ≤ x) : gap 0 x = yukawaPhi x := by
  simp [gap,min_eq_left hx,max_eq_right hx]

theorem precise_has (h : phaseOK (center a b) a b = true)
    (ht : val a < t) (ht' : t ≤ val b) (hc : Dyad.pos c < u) (hd : u ≤ Dyad.pos d) (j : YI) :
    Has (precise a b c d j.val) (priceY t u j) := by
  have ha : 0 ≤ val a := div_nonneg (by positivity) upos.le
  have ht0 := ha.trans_lt ht
  have hv : 0 ≤ Dyad.pos c := by unfold Dyad.pos; positivity
  have hu := hv.trans_lt hc
  have hj : 0 < rateY j := certificate.y_pos j
  have hy : Has (yVal j.val) (rateY j) := by
    unfold yVal; refine Eq.mp (congrArg (Has _) ?_) (point_has _)
    norm_num [rateY,val,unit]; ring
  have hz := entryY_has h ht ht' 0 j.val (by decide) j.isLt
  rw [proj_zero] at hz
  have hp : Has (hull (quotientAt 0 (yN j.val*b*d)) (quotientAt 0 (yN j.val*a*c)))
      (yukawaPhi (rateY j*t*u)) := by
    have hl := gap_has 0 (yN j.val*a*c)
    have hr := gap_has 0 (yN j.val*b*d)
    rw [arg_right j a c,show Adaptive.number 0 = 0 by simp [Adaptive.number]] at hl
    rw [arg_right j b d,show Adaptive.number 0 = 0 by simp [Adaptive.number]] at hr
    rw [← unit_gap (by positivity : 0 ≤ rateY j*t*u)]
    refine hull_has hr hl ?_ ?_
    · exact gap_anti le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left ht' hj.le) hd hu.le
        (mul_nonneg hj.le (ht0.le.trans ht')))
    · exact gap_anti le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left ht.le hj.le) hc.le hv (by positivity))
  refine ((hz.neg.mul hp).add ?_).mul (hy.mul (yuk_pref_has j))
  refine has_sum (F := fun i => (entryY screening a b (i+1) j.val).mul
    ((hull (fracAt a i j.val) (fracAt b i j.val)).mul
      (hull (pointPair b d i j.val) (pointPair a c i j.val)))) (fun i : YI => ?_)
  have he := entryY_has h ht ht' (i.val+1) j.val (by omega) j.isLt
  rw [proj_succ] at he
  obtain ⟨h1,h2⟩ := pair_has i j ht ht' hc hd
  exact he.mul (h1.mul h2)

theorem precise_le (h : phaseOK (center a b) a b = true)
    (ht : val a < t) (ht' : t ≤ val b) (hc : Dyad.pos c < u) (hd : u ≤ Dyad.pos d) :
    Ybound t u (val (preciseY a b c d)) := by
  have ht0 : 0 < t := lt_of_le_of_lt (div_nonneg (by positivity) upos.le) ht
  have hu : 0 < u := lt_of_le_of_lt (by unfold Dyad.pos; positivity) hc
  have hk := (has_sum (F := precise a b c d) (precise_has h ht ht' hc hd)).2
  refine combineY ht0 hu (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hk (by positivity)))
  rw [Finset.sum_comm,Finset.sum_comm (f := fun i j : YI => yf t (some i) j * extra t u i j),
    ← Finset.sum_add_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hr : 0 < rateY j := certificate.y_pos j
  rw [priceY,add_mul,add_mul]
  congr 1
  · rw [← Finset.sum_mul,correction,yukawaPhi_of_ne_zero (by positivity)]
    field_simp
    ring
  · rw [Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mixing,extra]
    have hi : 0 < rateY i := certificate.y_pos i
    field_simp

end Stage7C.Adaptive
