import PerdewSunSchurPSD6Cert.M1IntTail
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open Set
open PerdewSunSchurPSD
namespace PerdewSunSchurPSD6Cert.HermiteTaylor
open MellinInterval

theorem column_leading_16 {u : ℝ} (hu : 16 ≤ u) :
    directColumn 0 u ≤ -3 * Real.exp (-(widths 0*u^2)) := by
  obtain ⟨ha,hb,hc⟩ := column_numbers.1
  have hp : (4:ℝ)/5 ≤ widths 0 := by norm_num [widths]
  have hz : 100 ≤ widths 0*u^2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) hu 2
    linarith [mul_le_mul hp h (by norm_num) (by linarith)]
  have hq : quadratic (leadA 0) (leadB 0) (leadC 0) (widths 0*u^2) ≤ -96 := by
    let z := widths 0*u^2
    have hz' : 100 ≤ z := hz
    change leadA 0 + leadB 0*z + leadC 0*z^2 ≤ -96
    nlinarith only [ha,mul_le_mul_of_nonneg_right hb (by linarith : 0 ≤ z),
      mul_le_mul_of_nonneg_right hc (sq_nonneg z),hz',sq_nonneg (z-100)]
  rw [column_eq]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hb' := (column_pref hp (by norm_num [widths])).1
  linarith [mul_le_mul_of_nonneg_left hq (by linarith : 0 ≤ (widths 0/Real.pi)^(3/2:ℝ))]

theorem column_fast_16 {i : Fin 4} (hi : i ≠ 0) {u : ℝ} (hu : 16 ≤ u) :
    directColumn i u ≤ Real.exp (-(widths 0*u^2)) := by
  obtain ⟨ha,hb,hc,hw,hq⟩ := column_numbers.2 i hi
  have hp : (4:ℝ)/5 ≤ widths 0 := by norm_num [widths]
  let z := widths i*u^2
  let y := (widths i-widths 0)*u^2
  have hz : 0 ≤ z := mul_nonneg (by linarith) (sq_nonneg _)
  have hy : 128 ≤ y := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) hu 2
    dsimp [y]
    linarith [mul_le_mul (by linarith : 4/5 ≤ widths i-widths 0) h
      (by norm_num) (by linarith)]
  have hzy : z ≤ 2*y := by
    dsimp [z,y]
    linarith [mul_le_mul_of_nonneg_right hw (sq_nonneg u)]
  have hh : quadratic (leadA i) (leadB i) (leadC i) z ≤ 1+2*y+4*y^2 := by
    unfold quadratic
    nlinarith [mul_le_mul_of_nonneg_right hb hz,mul_le_mul_of_nonneg_right hc (sq_nonneg z),
      pow_le_pow_left₀ hz hzy 2]
  have hsmall : quadratic (leadA i) (leadB i) (leadC i) z * Real.exp (-y) ≤ 1/4096 := by
    have h₀ := joint_tail hy 0 (by decide)
    have h₁ := joint_tail hy 1 (by decide)
    have h₂ := joint_tail hy 2 (by decide)
    norm_num [MellinInterval.R,Q] at h₀ h₁ h₂
    linarith [mul_le_mul_of_nonneg_right hh (Real.exp_pos (-y)).le]
  have hpp := column_pref (by linarith : 4/5 ≤ widths i) hq
  have hn : 0 ≤ (widths i/Real.pi)^(3/2:ℝ) := by linarith [hpp.1]
  have hfinal : (widths i/Real.pi)^(3/2:ℝ) *
      (quadratic (leadA i) (leadB i) (leadC i) z * Real.exp (-y)) ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left hsmall hn,hpp.2]
  rw [column_eq,show -(widths i*u^2) = -y + -(widths 0*u^2) by dsimp [y]; ring,
    Real.exp_add,← mul_assoc,mul_assoc _ (quadratic _ _ _ _) (Real.exp (-y))]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hfinal
    (Real.exp_pos (-(widths 0*u^2))).le

theorem direct_tail_16 {u : ℝ} (hu : 16 ≤ u) : (∑ i : Fin 4, directColumn i u) ≤ 0 := by
  rw [Fin.sum_univ_four]
  linarith [column_leading_16 hu,column_fast_16 (i := 1) (by decide) hu,
    column_fast_16 (i := 2) (by decide) hu,column_fast_16 (i := 3) (by decide) hu]


def axis : ℝ := 1/1073741824

theorem axis_floor {u : ℝ} (hu : u ∈ Ioc (0:ℝ) 16) :
    axis^2*1000000 ≤ profile firstKnot knots u := by
  apply profile_floor ordered (show u ∈ Icc 0 16 from ⟨hu.1.le,hu.2⟩)
  · rw [show (0:ℝ) = firstKnot.x by norm_num [firstKnot],at_left ordered]
    norm_num [axis,firstKnot]
  · norm_num [axis,firstKnot,knots,profile,interp]
  · intro b hb h
    simp only [knots,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;>
      norm_num [axis]
    norm_num [Set.mem_Icc] at h

theorem axis_bound {t u : ℝ} (ht : 0 < t) (hd : t ≤ axis) (hu : u ∈ Ioc (0:ℝ) 16) :
    t*(1-alpha*(1+t)*u) + 2*u*hermiteSum witness t u ≤ 1000000 := by
  rw [contact_split ht]
  have h₁ : 100000000000*t^3 ≤ 1 := by
    have h := pow_le_pow_left₀ ht.le hd 3
    norm_num [axis] at h
    linarith
  have h₂ := mul_le_mul_of_nonneg_left
    (add_le_add (direct_global u) ((scaled_global ht u).trans h₁))
    (show 0 ≤ 2*u by have := hu.1; positivity)
  have ha : 0 < alpha := by norm_num [alpha]
  have h₃ : t*(1-alpha*(1+t)*u) ≤ t :=
    mul_le_of_le_one_right ht.le (sub_le_self _ (by have := hu.1; positivity))
  have h₄ : t ≤ 1 := hd.trans (by norm_num [axis])
  linarith [hu.2]

theorem scaled_tail_58 {t u : ℝ} (ht : 0 < t) (hu : 58 ≤ u) :
    1/u+2*(scaled t u/t) ≤ alpha*(1+t) := by
  have hv := scaled_weight ht (show 0 < u by linarith)
  have h : scaled t u / t ≤ 1150/3364 := by
    rw [div_le_iff₀ ht]
    apply hv.trans
    have h₂ : 3364 ≤ u^2 := by nlinarith
    linarith only [div_le_div_of_nonneg_left ht.le (by norm_num) h₂]
  have h₁ : 1/u ≤ 1/58 := one_div_le_one_div_of_le (by norm_num) hu
  unfold alpha
  linarith

end PerdewSunSchurPSD6Cert.HermiteTaylor
