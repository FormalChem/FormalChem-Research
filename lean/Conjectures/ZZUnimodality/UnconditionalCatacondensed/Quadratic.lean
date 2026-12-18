import Conjectures.ZZUnimodality.UnconditionalCatacondensed.LargeCover
import Conjectures.ZZUnimodality.UnconditionalCatacondensed.Binomial

namespace ZZCatacondensedUnimod.NoValley

private theorem tangent {x a c d B : ℝ} (hx : 0 < x) (hc : 0 < c)
    (hd : 0 < d) (hb : 0 < B)
    (check : let t := d*B/(x+c)^3; d+2*a < t*(3*x+c)-t^2/2)
    {h : ℝ} (hh : 0 ≤ h) :
    (h+c)^2*(d+2*(a-h^2)) < d*B := by
  let t := d*B/(x+c)^3
  have ht : 0 < t := by unfold t; positivity
  have et : t*(x+c)^3 = d*B := div_mul_cancel₀ _ (by positivity)
  change d+2*a < t*(3*x+c)-t^2/2 at check
  have ineq : d+2*(a-h^2) < t*(3*x+c-2*h) := by linarith only [check,sq_nonneg (t-2*h)]
  apply (mul_lt_mul_of_pos_left ineq (by positivity : 0 < (h+c)^2)).trans_le
  linarith only [et,mul_nonneg ht.le (mul_nonneg (sq_nonneg (x-h))
    (by positivity : 0 ≤ x+2*h+3*c))]

private theorem scale {k v l u a d x y : ℝ} (hk : 14 ≤ k) (hl : 0 < l)
    (lv : l ≤ v) (vu : v ≤ u) (hd : 0 < d) (hx : 0 < x)
    (he : 0 < k*a-y^2)
    (test : let t := d*(4*(13/14)*l*(1+l))/(x+27/100*(3/2+u))^3
            d+2*a < t*(3*x+27/100*(3/2+u))-t^2/2) :
    (|y|+(v+3/2))^2*(k*d+2*(k*a-y^2)) < 4*v*((k-1)*(1+v))*(k*d) := by
  let r := Real.sqrt k
  have kp : 0 < k := by linarith
  have rp : 0 < r := Real.sqrt_pos.2 kp
  have rk : r^2 = k := Real.sq_sqrt kp.le
  have vp := hl.trans_le lv
  have up := vp.trans_le vu
  let h := |y|/r
  let c := 27/100*(3/2+u)
  let B := 4*(13/14)*l*(1+l)
  have cp : 0 < c := by unfold c; positivity
  have hp : 0 ≤ h := by unfold h; positivity
  have eq : r*h = |y| := mul_div_cancel₀ _ rp.ne'
  have ec : v+3/2 ≤ r*c := by
    have rr : 1 ≤ r*(27/100) := by nlinarith only [rp,rk,hk]
    unfold c
    linarith only [vu,mul_le_mul_of_nonneg_right rr (by positivity : 0 ≤ 3/2+u)]
  have ez : k*h^2 = y^2 := by rw [← rk,← mul_pow,eq,sq_abs]
  have side : (|y|+(v+3/2))^2 ≤ k*(h+c)^2 := by
    rw [← rk,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [eq,ec]) 2
  have hh := tangent hx cp hd (by unfold B; positivity : 0 < B) test hp
  have rb : k*B ≤ 4*v*((k-1)*(1+v)) := by
    have p := mul_le_mul lv (add_le_add_right lv 1) (by positivity) vp.le
    unfold B
    linarith only [mul_le_mul_of_nonneg_left p kp.le,
      mul_nonneg (by linarith : 0 ≤ k-14) (by positivity : 0 ≤ v*(1+v))]
  apply (mul_le_mul_of_nonneg_right side (by positivity : 0 ≤ k*d+2*(k*a-y^2))).trans_lt
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right rb (by positivity : 0 ≤ k*d))
  rw [← ez]
  linarith only [mul_lt_mul_of_pos_left hh (by positivity : 0 < k^2)]

private theorem combine {E D X H G g d : ℝ} (he : 0 < E) (hd : 0 < d)
    (gp : 0 < g) (hn : 0 ≤ X) (hH : E+d ≤ H)
    (hX : X*(d+2*E) < D*d) (hD : D*(G-g) ≤ X*(G+g)) :
    G*E < g*H := by
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hH gp.le)
  have pos : 0 < D-X := by
    by_contra! bad
    linarith only [hX,mul_nonneg (show 0 ≤ X-D by linarith) hd.le,mul_nonneg hn he.le]
  apply lt_of_mul_lt_mul_left _ pos.le
  linarith only [mul_lt_mul_of_pos_right hX gp,mul_le_mul_of_nonneg_right hD he.le]

noncomputable def gap (k v j : ℝ) : ℝ :=
  1+2*k*v+k*(v-1)^2*(j-k+1)-(j-k*(1+v))^2

private theorem allowance {k v l u a y : ℝ} (hk : 14 ≤ k) (hl : 0 < l)
    (lv : l ≤ v) (vu : v ≤ u) (ha : a ≤ 2*l) (hy : y^2 < k*a) :
    let d := 2*l-a+7*l*(max 0 (max (l-1) (1-u)))^2
    k*a-y^2+k*d ≤ 1+2*k*v+k*(v-1)^2*(y+k*v+1)-y^2 := by
  have kp : 0 < k := by linarith
  have vp := hl.trans_le lv
  have y2 : y^2 < 2*k*v := by nlinarith only [hy,mul_le_mul_of_nonneg_left (ha.trans (by linarith : 2*l ≤ 2*v)) kp.le]
  have yr : 7*l ≤ y+k*v+1 := by
    have d : 0 ≤ y+k*v/2+1 := by
      by_contra! neg
      linarith only [y2,sq_nonneg (k*v/2-1),
        mul_neg_of_neg_of_pos neg (by linarith [mul_pos kp vp] : 0 < k*v/2+1-y)]
    linarith only [d,lv,mul_le_mul_of_nonneg_right hk vp.le]
  have radius : max 0 (max (l-1) (1-u)) ≤ |v-1| :=
    max_le (abs_nonneg _) (max_le (by linarith [le_abs_self (v-1)])
      (by linarith [neg_le_abs (v-1)]))
  have pow := pow_le_pow_left₀ (le_max_left _ _) radius 2
  rw [sq_abs] at pow
  dsimp only
  linarith only [mul_le_mul_of_nonneg_left lv kp.le,
    mul_le_mul_of_nonneg_left (mul_le_mul pow yr (by positivity) (sq_nonneg _)) kp.le]

open Polynomial ZZUnimodalityProof

/-- A pointwise quadratic minorant of the weighted coefficient difference,
valid for every exponent, without a support cutoff. -/
theorem quadratic_bound {i : ℕ} {s l u A x : ℝ} (hs : 0 < s)
    (hi : 14 ≤ i+1) (lv : l ≤ 1/s) (vu : 1/s ≤ u) (ok : scalarOK l u A x) :
    let k := (i:ℝ)+1
    let v := 1/s
    let μ := k*(1+v)
    ∃ G : ℝ, 0 < G ∧ ∀ j : ℕ,
      G*(k*(A*(1+u))-(j-μ)^2) < g i s j * gap k v j := by
  let k := (i:ℝ)+1
  let v := 1/s
  let a := A*(1+u)
  let d := 2*l-a+7*l*(max 0 (max (l-1) (1-u)))^2
  have hk : 14 ≤ k := by unfold k; exact_mod_cast hi
  have kp : 0 < k := by linarith
  have vp : 0 < v := by unfold v; positivity
  have sv : s*v = 1 := by unfold v; field_simp
  obtain ⟨hl,_,hx,ha,hd,t⟩ := ok
  change a ≤ 2*l at ha
  change 0 < d at hd
  obtain ⟨G,hG,h⟩ := peak_bound hs sv vp hi
  refine ⟨G,hG,?_⟩
  intro j
  let y := (j:ℝ)-k*(1+v)
  have av : k*a ≤ 2*k*v := by nlinarith only [mul_le_mul_of_nonneg_left (ha.trans (by linarith : 2*l ≤ 2*v)) kp.le]
  obtain ⟨ub,peak⟩ := h j
  change G*(k*a-y^2) < g i s j * gap k v j
  by_cases hij : i ≤ j
  case neg =>
    have neg : (j:ℝ)+1 ≤ i := by exact_mod_cast lt_of_not_ge hij
    have e : y ≤ -(1+k*v) := by unfold y k; linarith
    have yy : 2*k*v < y^2 := by
      nlinarith only [sq_nonneg (k*v),mul_nonneg (sub_nonneg.mpr e)
        (by linarith [mul_pos kp vp] : 0 ≤ -y+(1+k*v))]
    rw [show g i s j = 0 by simp [g,Nat.choose_eq_zero_of_lt (lt_of_not_ge hij)],zero_mul]
    exact mul_neg_of_pos_of_neg hG (sub_neg.mpr (av.trans_lt yy))
  have gp : 0 < g i s j := div_pos (by exact_mod_cast Nat.choose_pos hij) (by positivity)
  by_cases inner : y^2 < k*a
  · have br := peak hij (inner.le.trans av)
    have cmp := scale hk hl lv vu hd hx (sub_pos.mpr inner) t
    rw [show k-1 = (i:ℝ) by unfold k; ring] at cmp
    refine combine (sub_pos.mpr inner) (mul_pos kp hd) gp (sq_nonneg _) ?_ cmp br
    have aux := allowance hk hl lv vu ha inner
    rw [show y+k*v+1 = j-k+1 by unfold y; ring] at aux
    exact aux
  · apply lt_of_le_of_lt (mul_le_mul_of_nonpos_right ub (sub_nonpos.mpr (le_of_not_gt inner)))
    apply mul_lt_mul_of_pos_left _ gp
    have nn : 0 ≤ (j:ℝ)-k+1 := by unfold k; linarith [show (i:ℝ) ≤ j by exact_mod_cast hij]
    unfold gap
    change k*a-y^2 < 1+2*k*v+k*(v-1)^2*(j-k+1)-y^2
    linarith only [av,mul_nonneg (by positivity : 0 ≤ k*(v-1)^2) nn]

end ZZCatacondensedUnimod.NoValley
