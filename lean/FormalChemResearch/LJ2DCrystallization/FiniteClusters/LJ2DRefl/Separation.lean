module

public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ2DSeparationAndWitness

@[expose] public section

set_option synthInstance.maxSize 100000

namespace MorseAnd2DLJ.Replay

-- N4/level.json, triangle certificate, x in [1,2] and t in [0,1].
-- shift=1, force=4, mix=0. Both clipped coefficients lie in [-2,2].
theorem _ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Separation_profileTerm (u c : ℝ) (lo : 0 ≤ u) (hi : u ≤ 2)
    (hc : |c| ≤ 2) : -2 ≤ (2+c)*u^2 - (3+c)*u := by
  obtain ⟨a,b⟩ := abs_le.mp hc
  rcases le_total u 1 with h|h
  · nlinarith [mul_nonneg (sub_nonneg.mpr b) (mul_nonneg lo (sub_nonneg.mpr h)),
      sq_nonneg (4*u-5/2)]
  · nlinarith [mul_nonneg (show 0 ≤ 2+c by linarith) (mul_nonneg lo (sub_nonneg.mpr h))]

theorem separationCell {r x t hx hz : ℝ}
    (hr : r ∈ Set.Icc (8937/10000 : ℝ) (2237/2500))
    (hX : x ∈ Set.Icc (1:ℝ) 2) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (ha : |hx| ≤ 1) (hb : |hz| ≤ 1) :
    let u := (r^6)⁻¹
    let v := ((r*x)^6)⁻¹
    let w := ((r*(x+t))^6)⁻¹
    (-101468417169/20000000000 - (-9/8))/2 <
      (6*u^2-7*u)/2 + ((2+2*hx)*v^2-(3+2*hx)*v) +
      ((2+2*hz)*w^2-(3+2*hz)*w) := by
  obtain ⟨a,b⟩ := hr
  have rp : 0 < r := by linarith
  have bound (y : ℝ) (hy : 1 ≤ y) : 0 ≤ ((r*y)^6)⁻¹ ∧ ((r*y)^6)⁻¹ ≤ 2 := by
    have hh : (8937:ℝ)/10000 ≤ r*y := a.trans (le_mul_of_one_le_right rp.le hy)
    have hh' := pow_le_pow_left₀ (by norm_num) hh 6
    have hp : 0 < (r*y)^6 := by linarith
    exact ⟨by positivity, (inv_le_iff_one_le_mul₀ hp).2 (by linarith)⟩
  have hu : 19/10 ≤ (r^6)⁻¹ := by
    rw [← one_div, le_div_iff₀ (show 0 < r^6 by positivity)]
    linarith [pow_le_pow_left₀ rp.le b 6]
  have hv := bound x hX.1
  have hw := bound (x+t) (by linarith [hX.1,ht.1])
  dsimp only
  nlinarith only [hu, sq_nonneg ((r^6)⁻¹-19/10),
    _ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Separation_profileTerm _ (2*hx) hv.1 hv.2 (by rw [abs_mul]; norm_num; linarith),
    _ljp_Conjectures_MorseAnd2DLJ_LJ2DRefl_Separation_profileTerm _ (2*hz) hw.1 hw.2 (by rw [abs_mul]; norm_num; linarith)]

-- For the whole triangle box both direction cosines are already in [-1,1].
theorem triangleCell {r x t : ℝ}
    (hr : r ∈ Set.Icc (8937/10000 : ℝ) (2237/2500))
    (hX : x ∈ Set.Icc (1:ℝ) 2) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    let depth := (t*(2*x+t)-1)/2
    let hx := (-depth/x)/x
    let hz := ((1+depth)/(x+t))/(x+t)
    let u := (r^6)⁻¹
    let v := ((r*x)^6)⁻¹
    let w := ((r*(x+t))^6)⁻¹
    (-101468417169/20000000000 - (-9/8))/2 <
      (6*u^2-7*u)/2 + ((2+2*hx)*v^2-(3+2*hx)*v) +
      ((2+2*hz)*w^2-(3+2*hz)*w) := by
  let d := (t*(2*x+t)-1)/2
  have hx := hX.1
  have ht0 := ht.1
  have ht1 := ht.2
  have a : -1/2 ≤ d := by
    unfold d
    nlinarith [mul_nonneg ht0 (show 0 ≤ 2*x+t by linarith)]
  have b : d ≤ x := by
    unfold d
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (show 0 ≤ 2*x+t+1 by linarith)]
  have c : 1+d ≤ x+t := by
    unfold d
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (show 0 ≤ 2*x+t-1 by linarith)]
  have clip (q z : ℝ) (hz : 1 ≤ z) (l : -z ≤ q) (u : q ≤ z) :
      |q/z/z| ≤ 1 := by
    have pos : 0 < z := by linarith
    rw [abs_div,abs_div,abs_of_pos pos,div_le_iff₀ pos,div_le_iff₀ pos]
    nlinarith [abs_le.mpr ⟨l,u⟩]
  exact separationCell hr hX ht (clip (-d) x hx (by linarith) (by linarith))
    (clip (1+d) (x+t) (by linarith) (by linarith) c)

end MorseAnd2DLJ.Replay
