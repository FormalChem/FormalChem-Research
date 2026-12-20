import Stage8N2Sharp.Bernstein

open Real
noncomputable section
namespace Stage8N2Sharp
set_option maxHeartbeats 1200000

private theorem cube8 (x : ℝ) : (|x|^(8/3:ℝ))^3 = x^8 := by
  rw [← Real.rpow_mul_natCast (abs_nonneg _), show (8/3:ℝ)*(3:ℕ) = ↑(8:ℕ) by norm_num,
    Real.rpow_natCast, (show Even (8:ℕ) by decide).pow_abs]

private theorem cube4 : ((4:ℝ)^(4/3:ℝ))^3 = 256 := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 4)]
  norm_num

private theorem major_pos (u : ℝ) (hl : -1 ≤ u) (hr : u ≤ 2) : 0 < major u := by
  have hs : u^2 ≤ 4 := by nlinarith
  unfold major
  nlinarith only [hl,hs,mul_nonneg (sq_nonneg u)
    (show 0 ≤ -28+53*u-9*u^2+117 by linarith)]

private theorem one_axis (x : ℝ) (hx : x^2 ≤ 3) :
    |1+x|^(8/3:ℝ) + |1-x|^(8/3:ℝ) ≤ 4^(4/3:ℝ)*major (x^2-1) := by
  let u := x^2-1
  have hl : -1 ≤ u := by unfold u; nlinarith
  have hr : u ≤ 2 := by unfold u; linarith
  let z := |u|^(1/3:ℝ)
  have hz : 0 ≤ z := by unfold z; positivity
  have hz3 : z^3 = |u| := by
    simpa [z,one_div] using Real.rpow_inv_natCast_pow (abs_nonneg u) (by decide : 3 ≠ 0)
  have hg : 0 ≤ gap u z := by
    rcases le_total u 0 with h|h
    · rw [abs_of_nonpos h] at hz3
      rw [show u = -z^3 by linarith]
      apply bernstein_minus z hz
      by_contra! hz1
      have := pow_lt_pow_left₀ hz1 zero_le_one (by decide : 3 ≠ 0)
      linarith
    · rw [abs_of_nonneg h] at hz3
      rw [← hz3]
      apply bernstein_plus z hz
      by_contra! h'
      have := pow_lt_pow_left₀ h' (by norm_num) (by decide : 3 ≠ 0)
      linarith
  let a := |1+x|^(8/3:ℝ)
  let b := |1-x|^(8/3:ℝ)
  let k := (4:ℝ)^(4/3:ℝ)
  have hab : a*b = z^8 := by
    unfold a b z
    rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul,
      show (1+x)*(1-x) = -u by unfold u; ring,abs_neg,← Real.rpow_mul_natCast (abs_nonneg u)]
    norm_num
  have ha : a^3 = (1+x)^8 := cube8 _
  have hb : b^3 = (1-x)^8 := cube8 _
  have hs : a^3+b^3 = 2*(1+28*(1+u)+70*(1+u)^2+28*(1+u)^3+(1+u)^4) := by
    rw [ha,hb]; unfold u; ring
  have hk : k^3 = 256 := cube4
  have hk' : k ≤ 127/20 := by
    by_contra! h'
    have := pow_lt_pow_left₀ h' (by norm_num) (by decide : 3 ≠ 0)
    linarith
  let T := k*major u
  have hp := major_pos u hl hr
  have ht : 0 < T := by unfold T k; positivity
  have hT : T^3 - 3*a*b*T ≥ a^3 + b^3 := by
    unfold T
    rw [mul_pow,hk,hs,show 3*a*b = 3*z^8 by rw [mul_assoc,hab]]
    unfold gap at hg
    nlinarith only [hg,mul_le_mul_of_nonneg_left hk' (mul_nonneg (pow_nonneg hz 8) hp.le)]
  change a+b ≤ T
  by_contra! h
  have hh : 0 < (a+b)^2+(a+b)*T+T^2-3*a*b := by
    nlinarith only [sq_nonneg (a-b),mul_pos (ht.trans h) ht,sq_nonneg T,
      show 0 ≤ a*b by rw [hab]; positivity]
  linarith only [hT,mul_pos (sub_pos.mpr h) hh]

private theorem major_sum (a b c : ℝ) (h : a+b+c = 0) :
    major a + major b + major c ≤ 3 := by
  let s := (a^2+b^2+c^2)/3
  have e : 5000*(3-(major a + major b + major c)) =
      27*((a^2-s-53/54*a)^2+(b^2-s-53/54*b)^2+(c^2-s-53/54*c)^2) +
      215/108*(a^2+b^2+c^2) := by
    unfold major s
    rw [show c = -a-b by linarith]
    ring
  apply le_of_sub_nonneg
  have hn : 0 ≤ 5000*(3-(major a + major b + major c)) := by rw [e]; positivity
  linarith

theorem scalarS54 (s : Fin 3 → ℝ) (hs : ∑ i, s i ^ 2 = 1) :
    ∑ i, (|1+√3*s i|^(8/3:ℝ) + |1-√3*s i|^(8/3:ℝ)) ≤ 3*4^(4/3:ℝ) := by
  have h (i : Fin 3) : (√3*s i)^2 = 3*s i^2 := by rw [mul_pow,Real.sq_sqrt (by norm_num)]
  refine (Finset.sum_le_sum (fun i _ => one_axis (√3*s i) ?_)).trans ?_
  · rw [h]
    have hi := Finset.single_le_sum (f := fun j => s j^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    linarith
  · rw [← Finset.mul_sum,mul_comm (3:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Fin.sum_univ_three]
    apply major_sum
    simp_rw [h]
    rw [Fin.sum_univ_three] at hs
    linarith

def trial (r g : ℝ) := r/4*(1+√3*(g/r))^2

private theorem trial_pow (r g : ℝ) (hr : 0 ≤ r) :
    trial r g ^ (4/3:ℝ) = r^(4/3:ℝ)/4^(4/3:ℝ) * |1+√3*(g/r)|^(8/3:ℝ) := by
  unfold trial
  rw [Real.mul_rpow (by positivity) (sq_nonneg _),Real.div_rpow hr (by norm_num),
    ← sq_abs,← Real.rpow_natCast_mul (abs_nonneg _)]
  norm_num

theorem scalarS54_scaled (r : ℝ) (g : Fin 3 → ℝ) (hr : 0 ≤ r) (hg : ∑ i, g i^2 = r^2) :
    ∑ i, (trial r (g i)^(4/3:ℝ) + trial r (-g i)^(4/3:ℝ)) ≤ 3*r^(4/3:ℝ) := by
  rcases hr.eq_or_lt with e|hp
  · subst r
    simp [trial,Real.zero_rpow (by norm_num : (4/3:ℝ) ≠ 0)]
  have hs : ∑ i, (g i/r)^2 = 1 := by
    simp_rw [div_pow,← Finset.sum_div,hg,div_self (pow_ne_zero 2 hp.ne')]
  have h := mul_le_mul_of_nonneg_left (scalarS54 _ hs)
    (show 0 ≤ r^(4/3:ℝ)/4^(4/3:ℝ) by positivity)
  simp_rw [trial_pow _ _ hr,neg_div,mul_neg,← sub_eq_add_neg,← mul_add,← Finset.mul_sum]
  exact h.trans_eq (by field_simp)

theorem scalarS54_homogeneous (r : ℝ) (g : Fin 3 → ℝ) (hr : 0 ≤ r)
    (hg : ∑ i, g i^2 = r^2) :
    ∑ i, (|r+√3*g i|^(8/3:ℝ) + |r-√3*g i|^(8/3:ℝ)) ≤
      3*4^(4/3:ℝ)*r^(8/3:ℝ) := by
  rcases hr.eq_or_lt with h|hp
  · subst r
    have e (i : Fin 3) : g i = 0 := by
      have hi := Finset.single_le_sum (f := fun j => g j^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith
    simp [e,Real.zero_rpow (by norm_num : (8/3:ℝ) ≠ 0)]
  have hs : ∑ i, (g i/r)^2 = 1 := by
    simp_rw [div_pow,← Finset.sum_div,hg,div_self (pow_ne_zero 2 hp.ne')]
  have e (x : ℝ) : |r+√3*x|^(8/3:ℝ) = |1+√3*(x/r)|^(8/3:ℝ)*r^(8/3:ℝ) := by
    rw [← Real.mul_rpow (abs_nonneg _) hr,← abs_of_pos hp,← abs_mul,abs_of_pos hp,
      show (1+√3*(x/r))*r = r+√3*x by field_simp]
  have e' (x : ℝ) : |r-√3*x|^(8/3:ℝ) = |1-√3*(x/r)|^(8/3:ℝ)*r^(8/3:ℝ) := by
    simpa only [neg_div,mul_neg,← sub_eq_add_neg] using e (-x)
  simp_rw [e,e',← add_mul,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (scalarS54 _ hs) (by positivity)

end Stage8N2Sharp
