import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Arithmetic

namespace ZZCatacondensedUnimod.Bounds
open Fr

theorem lower_spec (p P a b z : Fr) {x : ℝ}
    (hx : p.val ≤ x) (hX : x ≤ P.val) (hz : 0 ≤ z.val) :
    (lower p P a b z).val ≤ (1-x)*a.val+x*b.val-x*(1-x)*z.val := by
  unfold lower
  dsimp only
  split
  next h =>
    simp only [le_iff,val_add,val_sub,val_mul] at h
    simp only [quad,val_sub,val_mul,val_add,val_one]
    linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h),
      mul_nonneg hz (sq_nonneg (x-p.val))]
  next h =>
    split
    next hu =>
      simp only [le_iff,val_add,val_sub,val_mul] at hu
      simp only [quad,val_sub,val_mul,val_add,val_one]
      linarith only [mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hu),
        mul_nonneg hz (sq_nonneg (x-P.val))]
    next hu =>
      simp only [le_iff,val_add,val_sub,val_mul,not_le] at h hu
      have zp : 0 < z.val := by
        by_contra! neg
        rw [le_antisymm neg hz] at h hu
        linarith
      rw [val_sub,val_div (by simp; positivity)]
      simp only [val_sq,val_add,val_sub]
      field_simp
      linarith only [sq_nonneg (a.val+z.val-b.val-2*x*z.val)]

theorem sqBound {lo hi : Fr} {x : ℝ} (hl : lo.val ≤ x) (hu : x ≤ hi.val) :
    x^2 ≤ (high lo.sq hi.sq).val := by
  rw [val_high,val_sq,val_sq]
  rcases le_total x 0 with h|h
  · apply le_trans _ (le_max_left ..); nlinarith
  · exact (pow_le_pow_left₀ h hu _).trans (le_max_right ..)

theorem prob_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : x/(1+x) ≤ y/(1+y) := by
  have hy := hx.trans h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem product_low {p P q : Fr} {v w : ℝ} (hp : p.val ≤ v) (hP : v ≤ P.val)
    (hv : 0 ≤ v) (hq : q.val ≤ w) : (low (p*q) (P*q)).val ≤ v*w := by
  simp only [val_low,val_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left hq hv)
  rcases le_total 0 q.val with h|h
  · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_right hp h)
  · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_right hP h)

theorem product_high {p P q : Fr} {v w : ℝ} (hp : p.val ≤ v) (hP : v ≤ P.val)
    (hv : 0 ≤ v) (hq : w ≤ q.val) : v*w ≤ (high (p*q) (P*q)).val := by
  simp only [val_high,val_mul]
  apply (mul_le_mul_of_nonneg_left hq hv).trans
  rcases le_total 0 q.val with h|h
  · exact (mul_le_mul_of_nonneg_right hP h).trans (le_max_right ..)
  · exact (mul_le_mul_of_nonpos_right hp h).trans (le_max_left ..)

theorem mix_low {p u U : Fr} {x v : ℝ} (hp : p.val ≤ x) (hu : u.val ≤ v)
    (hU : v ≤ U.val) (hv : v ≤ 1) :
    (low (mix p u) (mix p U)).val ≤ x+(1-x)*v := by
  simp only [mix,val_low,val_add,val_mul,val_sub,val_one]
  rcases le_total p.val 1 with h|h
  · apply (min_le_left ..).trans
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu),
      mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hv)]
  · apply (min_le_right ..).trans
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hU),
      mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hv)]

theorem mix_high {p u U : Fr} {x v : ℝ} (hp : x ≤ p.val) (hu : u.val ≤ v)
    (hU : v ≤ U.val) (hv : v ≤ 1) :
    x+(1-x)*v ≤ (high (mix p u) (mix p U)).val := by
  simp only [mix,val_high,val_add,val_mul,val_sub,val_one]
  rcases le_total p.val 1 with h|h
  · apply le_trans _ (le_max_right ..)
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hU),
      mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hv)]
  · apply le_trans _ (le_max_left ..)
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu),
      mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hv)]

theorem interpolate_cover (u U : Fr) (d : ℕ) {x : ℝ} (lo : u.val ≤ x) (hi : x ≤ U.val) :
    ∃ j ≤ d, (interpolate u U d j).val ≤ x ∧ x ≤ (interpolate u U d (j+1)).val := by
  have go (n : ℕ) (hn : n ≤ d+1) (hl : x ≤ (interpolate u U d n).val) :
      x ≤ u.val ∨ ∃ j ≤ d, (interpolate u U d j).val ≤ x ∧ x ≤ (interpolate u U d (j+1)).val := by
    induction n with
    | zero => exact Or.inl (by simpa [interpolate] using hl)
    | succ i ih =>
      rcases le_total x (interpolate u U d i).val with h|h
      · exact ih (by omega) h
      · exact Or.inr ⟨i,by omega,h,hl⟩
  rcases go (d+1) le_rfl (by simpa [interpolate]) with e|h
  · refine ⟨0,Nat.zero_le _,lo,?_⟩
    unfold interpolate
    split
    · exact e
    split
    · exact hi
    rw [val_add,val_mul,val_sub]
    exact e.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (lo.trans hi))
      (by unfold val; simp; positivity)))
  · exact h

end ZZCatacondensedUnimod.Bounds
