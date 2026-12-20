import Border

namespace RefinedBMV.Phase5R5
noncomputable section

/-- The nine expressions after clearing the positive common gains for each pair. -/
structure NineRows (W : W4) (g h k : ℝ) : Prop where
  r311 : 0 ≤ q311 W
  r221 : 0 ≤ q221 W
  r212 : 0 ≤ q212 W
  r113a : 0 ≤ 8*q113 W*g + q212 W*k
  r113b : 0 ≤ q113 W*k + q014 W*g
  r122a : 0 ≤ q122 W*g + q212 W*h
  r122b : 0 ≤ 2*q122 W*h + 3*q032 W*g
  r131a : 0 ≤ 3*q131 W*g + 2*q221 W*h
  r131b : 0 ≤ q131 W*h + 6*q041 W*g

theorem donor_square {A C a b c g h x y : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hg : 0 < g) (hh : 0 < h) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ A*b*g + a*h) (hv : 0 ≤ C*b*h + c*g)
    (hs : 0 ≤ A*(g*x)^2-(g*x)*(h*y)+C*(h*y)^2) :
    0 ≤ a*x^2 + b*x*y + c*y^2 := by
  by_cases hb : 0 ≤ b
  · positivity
  apply nonneg_of_mul_nonneg_right _ (mul_pos hg hh)
  rw [show (g*h)*(a*x^2 + b*x*y + c*y^2) =
    (A*b*g + a*h)*g*x^2 + (C*b*h+c*g)*h*y^2 +
    (-b)*(A*(g*x)^2-(g*x)*(h*y)+C*(h*y)^2) by ring]
  have : 0 ≤ -b := by linarith
  positivity

theorem three_forms (x y : ℝ) :
    0 ≤ 1/2*x^2-x*y+1*y^2 ∧ 0 ≤ 15/16*x^2-x*y+2/3*y^2 ∧
    0 ≤ 3/2*x^2-x*y+1/6*y^2 := by
  refine ⟨?_,?_,?_⟩
  · nlinarith only [sq_nonneg (x-y), sq_nonneg y]
  · nlinarith only [sq_nonneg (15*x-8*y), sq_nonneg y]
  · nlinarith only [sq_nonneg (3*x-y)]

structure Boundary (W : W4) : Prop where
  r014 : 0 ≤ q014 W
  r023 : 0 ≤ q023 W
  r032 : 0 ≤ q032 W
  r041 : 0 ≤ q041 W
  r104 : 0 ≤ q104 W
  r140 : 0 ≤ q140 W
  r203 : 0 ≤ q203 W
  r230 : 0 ≤ q230 W
  r302 : 0 ≤ q302 W
  r320 : 0 ≤ q320 W
  r401 : 0 ≤ q401 W
  r410 : 0 ≤ q410 W

set_option maxHeartbeats 1600000 in
theorem border_nonneg {W : W4} {g h k x y z : ℝ}
    (hw : Boundary W) (hg : 0 < g) (hh : 0 < h) (hk : 0 < k)
    (r : NineRows W g h k) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    0 ≤ borderPoly W x y z := by
  have p := donor_square (a := q212 W/16) (b := q113 W) (c := q014 W)
    (by linarith only [r.r212]) hw.r014 hg hk hx hz
    (by linarith only [r.r113a]) (by linarith only [r.r113b]) (three_forms _ _).1
  have q := donor_square (a := 15*q212 W/16) (b := q122 W) (c := q032 W)
    (by linarith only [r.r212]) hw.r032 hg hh hx hy
    (by linarith only [r.r122a]) (by linarith only [r.r122b]) (three_forms _ _).2.1
  have s := donor_square (a := q221 W) (b := q131 W) (c := q041 W)
    r.r221 hw.r041 hg hh hx hy
    (by linarith only [r.r131a]) (by linarith only [r.r131b]) (three_forms _ _).2.2
  have p' := mul_nonneg (by positivity : 0 ≤ y*z^2) p
  have q' := mul_nonneg (by positivity : 0 ≤ y*z^2) q
  have s' := mul_nonneg (by positivity : 0 ≤ y^2*z) s
  obtain ⟨_,a,_,_,b,c,d,e,f,l,m,n⟩ := hw
  have hj := r.r311
  have rest : 0 ≤ q023 W*y^2*z^3 + q104 W*x*z^4 + q140 W*x*y^4 +
      q203 W*x^2*z^3 + q230 W*x^2*y^3 + q302 W*x^3*z^2 + q311 W*x^3*y*z +
      q320 W*x^3*y^2 + q401 W*x^4*z + q410 W*x^4*y := by positivity
  unfold borderPoly
  linarith only [p', q', s', rest]

end
end RefinedBMV.Phase5R5
