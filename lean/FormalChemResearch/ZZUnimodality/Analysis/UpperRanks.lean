module

public import FormalChemResearch.ZZUnimodality.Analysis.Zones

@[expose] public section
namespace FormalChemResearch.ZZ.Analysis.Calibration

structure LargeBox where
  lo : ℚ
  hi : ℚ
  A : ℚ
  x : ℚ

def largeSegment (b : LargeBox) : Segment := ⟨b.lo,b.hi,b.A⟩

/-- The tangent at x to the reciprocal square gives a quadratic minorant.
All constants in the discriminant check are rational. -/
def scalarOK {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (l u A x : K) : Prop :=
  let a := A*(1+u)
  let d := 2*l-a+7*l*(max 0 (max (l-1) (1-u)))^2
  let B := 4*(13/14)*l*(1+l)
  let c := (27/100)*(3/2+u)
  let t := d*B/(x+c)^3
  0 < l ∧ 0 ≤ A ∧ 0 < x ∧ a ≤ 2*l ∧ 0 < d ∧
    d+2*a < t*(3*x+c)-t^2/2

def largeOK (b : LargeBox) : Prop :=
  1 < b.lo ∧ b.lo ≤ b.hi ∧ scalarOK (1/(b.hi-1)) (1/(b.lo-1)) b.A b.x

instance : DecidablePred largeOK := fun b => by unfold largeOK scalarOK; dsimp; infer_instance

def largeTable : List (ActivityZone × List LargeBox) :=
[
  (⟨1/3, 3/5, 1⟩, [
    ⟨4/3, 7/5, 6/5, 4041/1000⟩,
    ⟨7/5, 22/15, 6/5, 31/10⟩,
    ⟨22/15, 3/2, 6/5, 2779/1000⟩,
    ⟨3/2, 23/15, 6/5, 2447/1000⟩,
    ⟨23/15, 47/30, 6/5, 1077/500⟩,
    ⟨47/30, 8/5, 6/5, 1891/1000⟩]),
  (⟨3/5, 39/50, 7/10⟩, [
    ⟨8/5, 649/400, 7/6, 219/125⟩,
    ⟨649/400, 329/200, 280/249, 1617/1000⟩,
    ⟨329/200, 169/100, 140/129, 669/500⟩,
    ⟨169/100, 347/200, 70/69, 1141/1000⟩,
    ⟨347/200, 703/400, 20/21, 11/10⟩,
    ⟨703/400, 89/50, 280/303, 513/500⟩]),
  (⟨39/50, 4/5, 13/20⟩, [
    ⟨89/50, 9/5, 5/6, 1021/1000⟩]),
  (⟨4/5, 13/10, 3/5⟩, [
    ⟨9/5, 293/160, 3/4, 489/500⟩,
    ⟨293/160, 149/80, 96/133, 921/1000⟩,
    ⟨149/80, 303/160, 16/23, 877/1000⟩,
    ⟨303/160, 77/40, 96/143, 211/250⟩,
    ⟨77/40, 313/160, 24/37, 411/500⟩,
    ⟨313/160, 159/80, 32/51, 807/1000⟩,
    ⟨159/80, 41/20, 48/79, 759/1000⟩,
    ⟨41/20, 169/80, 4/7, 751/1000⟩,
    ⟨169/80, 87/40, 48/89, 151/200⟩,
    ⟨87/40, 23/10, 24/47, 711/1000⟩]),
  (⟨13/10, 8/5, 7/10⟩, [
    ⟨23/10, 19/8, 7/13, 727/1000⟩,
    ⟨19/8, 49/20, 28/55, 93/125⟩,
    ⟨49/20, 13/5, 14/29, 89/125⟩]),
  (⟨8/5, 33/20, 9/10⟩, [
    ⟨13/5, 53/20, 9/16, 363/500⟩]),
  (⟨33/20, 7/4, 19/20⟩, [
    ⟨53/20, 27/10, 19/33, 717/1000⟩,
    ⟨27/10, 11/4, 19/34, 723/1000⟩]),
  (⟨7/4, 7/3, 1⟩, [
    ⟨11/4, 271/96, 4/7, 703/1000⟩,
    ⟨271/96, 139/48, 96/175, 709/1000⟩,
    ⟨139/48, 73/24, 48/91, 341/500⟩,
    ⟨73/24, 51/16, 24/49, 137/200⟩,
    ⟨51/16, 10/3, 16/35, 681/1000⟩])]
theorem largeChecked : checked largeSegment largeOK largeTable := by decide +kernel

theorem real_box {b : LargeBox} {s : ℝ} (ok : largeOK b)
    (lo : (b.lo:ℝ) ≤ 1+s) (hi : 1+s ≤ (b.hi:ℝ)) :
    ∃ l u x : ℝ, l ≤ 1/s ∧ 1/s ≤ u ∧ scalarOK l u b.A x := by
  refine ⟨↑(1/(b.hi-1)),↑(1/(b.lo-1)),↑b.x,?_,?_,?_⟩
  · push_cast
    have h : (1:ℝ) < b.lo := by exact_mod_cast ok.1
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · push_cast
    have h : (1:ℝ) < b.lo := by exact_mod_cast ok.1
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · have ha := ok.2.2
    unfold scalarOK at ha ⊢
    dsimp only at ha ⊢
    obtain ⟨a,hA,hx,c,d,e⟩ := ha
    refine ⟨by exact_mod_cast a, by exact_mod_cast hA, by exact_mod_cast hx,
      by exact_mod_cast c, ?_, ?_⟩
    · simpa only [Rat.cast_zero,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,
        Rat.cast_max,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr d
    · simpa only [Rat.cast_zero,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,
        Rat.cast_max,Rat.cast_one,Rat.cast_ofNat,Rat.cast_div] using (Rat.cast_lt (K := ℝ)).mpr e

end FormalChemResearch.ZZ.Analysis.Calibration

namespace FormalChemResearch.ZZ.Analysis.Calibration
noncomputable section

/-- Weight of the contribution to the coefficient just below the calibrated rank. -/
def g (i : ℕ) (s : ℝ) (n : ℕ) : ℝ := n.choose i / (1+s)^n

variable {s v : ℝ} {i n : ℕ}

private theorem g_pos (hs : 0 < s) (hn : i ≤ n) : 0 < g i s n :=
  div_pos (by exact_mod_cast Nat.choose_pos hn) (by positivity)

private theorem recurrence (hs : 0 < s) (hv : s*v = 1) (hn : i ≤ n) :
    v * (n+1) * g i s n = (1+v) * (n+1-(i:ℝ)) * g i s (n+1) := by
  have step := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq n i)
  push_cast [Nat.cast_sub (by omega : i ≤ n+1)] at step
  unfold g
  rw [pow_succ]
  field_simp
  linear_combination (v+1) * step + ((n:ℝ)+1) * n.choose i * hv

private theorem join {a b c D x y : ℝ} (ab : b ≤ a) (bc : c ≤ b) (hc : 0 < c)
    (hd : 0 < D) (l : D*(a-b) ≤ x*(a+b)) (r : D*(b-c) ≤ y*(b+c)) :
    D*(a-c) ≤ (x+y)*(a+c) := by
  have hb := hc.trans_le bc
  have ha := hb.trans_le ab
  rw [← div_le_iff₀ (by positivity : 0 < a+c)]
  apply le_trans _ (add_le_add ((div_le_iff₀ (by positivity : 0 < a+b)).mpr l)
    ((div_le_iff₀ (by positivity : 0 < b+c)).mpr r))
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr ab)
    (mul_nonneg (sub_nonneg.mpr bc) (sub_nonneg.mpr (bc.trans ab)))]

private def rad (m : ℝ) (j : ℕ) := ((j:ℝ)-m+1/2)^2

private theorem next (hs : 0 < s) (hv : s*v = 1) (hn : i ≤ n) :
    let m := i*(1+v)
    (4*v*m + 2*(2*v+1)*(n+1-m)) * (g i s n - g i s (n+1)) =
      (rad m (n+1)-rad m n)*(g i s n + g i s (n+1)) := by
  dsimp only [rad]
  push_cast
  linear_combination 4 * recurrence hs hv hn

private theorem leftBound (hs : 0 < s) (hv : s*v = 1) (vp : 0 < v)
    {m D : ℝ} {j : ℕ} (hm : m = i*(1+v)) (hj : (j:ℝ) ≤ m)
    (hn : i ≤ n) (le : n ≤ j) (hd : 0 < D)
    (bound : D ≤ 4*v*m + 2*(2*v+1)*(n+1-m)) :
    g i s n ≤ g i s j ∧ D*(g i s j-g i s n) ≤ rad m n*(g i s j+g i s n) := by
  induction le using Nat.decreasingInduction with
  | self =>
    have hp := g_pos hs hn
    exact ⟨le_rfl,by simp only [sub_self,mul_zero]; unfold rad; positivity⟩
  | of_succ n lt ih =>
    have inc : (n:ℝ)+1 ≤ m := by exact (by exact_mod_cast lt : (n:ℝ)+1 ≤ j).trans hj
    have step := next hs hv hn
    dsimp only at step
    rw [← hm] at step
    have decrease : rad m (n+1) ≤ rad m n := by unfold rad; push_cast; linarith
    have pos := g_pos hs hn
    have pos' := g_pos hs (hn.trans (Nat.le_succ _))
    have mono : g i s n ≤ g i s (n+1) := by
      apply sub_nonpos.mp
      apply nonpos_of_mul_nonpos_right _ (hd.trans_le bound)
      rw [step]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr decrease) (by positivity)
    have localStep : D*(g i s (n+1)-g i s n) ≤
        (rad m n-rad m (n+1))*(g i s (n+1)+g i s n) := by
      apply (mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr mono)).trans
      linarith only [step]
    obtain ⟨ub,prev⟩ := ih (by omega) (by push_cast; linarith)
    exact ⟨mono.trans ub,by simpa only [add_sub_cancel] using join ub mono pos hd prev localStep⟩

private theorem rightBound (hs : 0 < s) (hv : s*v = 1) (vp : 0 < v)
    {m : ℝ} {j : ℕ} (hm : m = i*(1+v)) (hj : m < (j:ℝ)+1)
    (hi : i ≤ j) (le : j ≤ n) (hd : 0 < 4*v*m) :
    g i s n ≤ g i s j ∧ 4*v*m*(g i s j-g i s n) ≤ rad m n*(g i s j+g i s n) := by
  induction n, le using Nat.le_induction with
  | base =>
    have hp := g_pos hs hi
    exact ⟨le_rfl,by simp only [sub_self,mul_zero]; unfold rad; positivity⟩
  | succ n le ih =>
    have inc : m ≤ (n:ℝ)+1 := by linarith [show (j:ℝ) ≤ n by exact_mod_cast le]
    have step := next hs hv (hi.trans le)
    dsimp only at step
    rw [← hm] at step
    have increase : rad m n ≤ rad m (n+1) := by unfold rad; push_cast; linarith
    have pos := g_pos hs (hi.trans le)
    have pos' := g_pos hs (hi.trans (le.trans (Nat.le_succ _)))
    have bound : 4*v*m ≤ 4*v*m + 2*(2*v+1)*(n+1-m) :=
      le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr inc))
    have mono : g i s (n+1) ≤ g i s n := by
      apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_right _ (hd.trans_le bound)
      rw [step]
      exact mul_nonneg (sub_nonneg.mpr increase) (by positivity)
    have localStep : 4*v*m*(g i s n-g i s (n+1)) ≤
        (rad m (n+1)-rad m n)*(g i s n+g i s (n+1)) :=
      (mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr mono)).trans_eq step
    exact ⟨mono.trans ih.1,by simpa only [add_sub_cancel] using join ih.1 mono pos' hd ih.2 localStep⟩

private theorem compare_left {v k h c D : ℝ} (vp : 0 < v) (hk : 14 ≤ k)
    (hc : c = v+3/2) (hh : c ≤ h) (hy : h^2 ≤ 2*k*v)
    (hd : D = 4*v*((k-1)*(1+v))) :
    D*(c-h)^2 ≤ (h+c)^2 * (D-2*(2*v+1)*h) := by
  have cp : 0 < c := by linarith
  have hp := cp.trans_le hh
  have bound : (h+c)^2 ≤ 8*k*v := by
    nlinarith only [hy,mul_nonneg (sub_nonneg.mpr hh) (by positivity : 0 ≤ 3*h+c)]
  have aux : 8*k*v*(2*v+1) ≤ 2*c*D := by
    rw [hd,hc]
    have a : 0 ≤ (k-1)*(v^2+v/2+1/2)-(2*v+1) := by
      nlinarith only [mul_nonneg (by linarith : 0 ≤ k-14)
        (by positivity : 0 ≤ v^2+v/2+1/2),sq_nonneg v,vp]
    linarith only [mul_nonneg vp.le a]
  have e := (mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ 2*v+1)).trans aux
  linarith only [mul_le_mul_of_nonneg_left e hp.le]

/-- A uniform comparison with the maximum. The reciprocal activity is v. -/
theorem peak_bound (hs : 0 < s) (hv : s*v = 1) (vp : 0 < v) (hi : 14 ≤ i+1) :
    let k := (i:ℝ)+1
    let μ := k*(1+v)
    let D := 4*v*(i*(1+v))
    ∃ G : ℝ, 0 < G ∧ ∀ n : ℕ, g i s n ≤ G ∧
      (i ≤ n → ((n:ℝ)-μ)^2 ≤ 2*k*v →
        D*(G-g i s n) ≤ (|(n:ℝ)-μ|+(v+3/2))^2*(G+g i s n)) := by
  let k := (i:ℝ)+1
  let m := (i:ℝ)*(1+v)
  let j := ⌊m⌋₊
  have hk : 14 ≤ k := by dsimp [k]; exact_mod_cast hi
  have ip : 0 < (i:ℝ) := by unfold k at hk; linarith
  have mp : 0 < m := by unfold m; positivity
  have ij : i ≤ j := Nat.le_floor (by unfold m; nlinarith)
  have jm : (j:ℝ) ≤ m := Nat.floor_le mp.le
  have mj : m < (j:ℝ)+1 := Nat.lt_floor_add_one m
  have gp := g_pos hs ij
  have dp : 0 < 4*v*m := by positivity
  refine ⟨g i s j,gp,?_⟩
  intro n
  by_cases nn : i ≤ n
  case neg =>
    have zero : g i s n = 0 := by simp [g,Nat.choose_eq_zero_of_lt (lt_of_not_ge nn)]
    exact ⟨zero.le.trans gp.le,fun a => (nn a).elim⟩
  rcases le_or_gt j n with h|h
  · obtain ⟨ub,bd⟩ := rightBound hs hv vp rfl mj ij h dp
    refine ⟨ub,fun _ _ => bd.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg gp.le (g_pos hs nn).le))⟩
    unfold rad
    have e : (n:ℝ)-m+1/2 = (n:ℝ)-k*(1+v)+(v+3/2) := by unfold m k; ring
    rw [e,← sq_abs ((n:ℝ)-k*(1+v)+(v+3/2))]
    apply pow_le_pow_left₀ (abs_nonneg _)
    simpa only [abs_of_pos (by positivity : 0 < v+3/2)] using
      abs_add_le ((n:ℝ)-k*(1+v)) (v+3/2)
  · let d := 4*v*m + 2*(2*v+1)*(n+1-m)
    have inc : (n:ℝ)+1 ≤ m := (show (n:ℝ)+1 ≤ j by exact_mod_cast h).trans jm
    have pd : 0 < d := by
      have ni : (i:ℝ) ≤ n := by exact_mod_cast nn
      dsimp [d,m]
      nlinarith only [ni,ip,vp,mul_le_mul_of_nonneg_left ni vp.le,mul_pos ip vp]
    obtain ⟨ub,bd⟩ := leftBound hs hv vp rfl jm nn h.le pd le_rfl
    refine ⟨ub,?_⟩
    intro _ hy
    let y := k*(1+v)-(n:ℝ)
    have cy : v+3/2 ≤ y := by unfold y k; unfold m at inc; linarith
    have yy : y^2 ≤ 2*k*v := by unfold y; rw [sub_sq_comm]; exact hy
    have cr := compare_left vp hk rfl cy yy (D := 4*v*m) (by unfold m k; ring)
    have tr : 4*v*m * rad m n ≤ (y+(v+3/2))^2*d := by
      rw [show rad m n = (v+3/2-y)^2 by unfold rad m y k; ring]
      apply cr.trans
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      unfold d y k m
      nlinarith
    have en : |(n:ℝ)-k*(1+v)| = y := by
      rw [abs_of_nonpos (by unfold y at cy; linarith)]
      unfold y; ring
    change 4*v*m*_ ≤ (|(n:ℝ)-k*(1+v)|+(v+3/2))^2*_
    rw [en]
    apply le_of_mul_le_mul_left _ pd
    linarith only [mul_le_mul_of_nonneg_left bd dp.le,
      mul_le_mul_of_nonneg_right tr (add_nonneg gp.le (g_pos hs nn).le)]

end
end FormalChemResearch.ZZ.Analysis.Calibration

namespace FormalChemResearch.ZZ.Analysis.Calibration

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

open Polynomial FormalChemResearch.ZZ.Tilt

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

end FormalChemResearch.ZZ.Analysis.Calibration
