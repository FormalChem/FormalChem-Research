import Conjectures.ZZUnimodality.UnconditionalCatacondensed.ActivityCover

namespace ZZCatacondensedUnimod.NoValley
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
end ZZCatacondensedUnimod.NoValley
