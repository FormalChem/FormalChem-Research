import InteriorForm
namespace RefinedBMV.AllNCubic

open Finset
noncomputable section

private def originTerm (n l i : ℕ) :=
  InteriorJet.rate ((1/2:ℝ)-(l:ℝ)/n) ((1/2:ℝ)-((l-i:ℕ):ℝ)/n)

private def origin (n : ℕ) :=
  ((InteriorJet.sum (range (n+1)) fun l =>
      InteriorJet.sum (range (l+1)) (originTerm n l)).sub
    ((InteriorJet.rate (-1/6) (1/6)).smul ((compositions n 3).card:ℝ)))

private theorem origin_exp (n l i : ℕ) (hi : i ≤ l) (x y : ℝ) :
    (originTerm n l i).val x y = Real.exp ((x+y)/2) *
      (iA (n:ℝ)⁻¹ x)^i*(iB (n:ℝ)⁻¹ x y)^(l-i) := by
  dsimp only [originTerm,InteriorJet.rate,iA,iB]
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Nat.cast_sub hi]
  congr 1; ring

private theorem origin_center (n : ℕ) (hn : 1 ≤ n) (x y : ℝ) :
    (InteriorJet.rate (-1/6) (1/6)).val x y = Real.exp ((x+y)/2)*
      (iA (n:ℝ)⁻¹ x * iB (n:ℝ)⁻¹ x y)^((n:ℝ)/3) := by
  dsimp only [InteriorJet.rate,iA,iB]
  rw [← Real.exp_add (-((n:ℝ)⁻¹)*x),← Real.exp_mul,← Real.exp_add]
  congr 1
  field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast (by omega : n ≠ 0)]
  ring

private theorem mass_count (n : ℕ) : mass n * ((compositions n 3).card:ℝ) = 1 :=
  inv_mul_cancel₀ (inv_pos.mp (mass_pos n)).ne'

private theorem origin_val (n : ℕ) (hn : 1 ≤ n) (x y : ℝ) :
    mass n*(origin n).val x y = Real.exp ((x+y)/2) *
      deltaKernel n 3 ![iA (n:ℝ)⁻¹ x,iB (n:ℝ)⁻¹ x y,1] := by
  let a := iA (n:ℝ)⁻¹ x
  let b := iB (n:ℝ)⁻¹ x y
  let E := Real.exp ((x+y)/2)
  have sw : ![a,b,(1:ℝ)] ∘ Equiv.swap (0:Fin 3) 1 = ![b,a,1] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  have hk := deltaKernel_perm n 3 ![a,b,(1:ℝ)] (Equiv.swap 0 1)
  rw [sw] at hk
  change _ = E*deltaKernel n 3 ![a,b,1]
  rw [← hk,kernel_triangle]; simp only [one_pow,mul_one]
  dsimp only [origin,InteriorJet.sub,InteriorJet.add,InteriorJet.smul,InteriorJet.sum]
  rw [origin_center n hn]
  have hsum : (∑ l ∈ range (n+1), ∑ i ∈ range (l+1), (originTerm n l i).val x y) =
      E * ∑ l ∈ range (n+1), ∑ i ∈ range (l+1), a^i*b^(l-i) := by
    rw [mul_sum]; apply sum_congr rfl; intro l _
    rw [mul_sum]; apply sum_congr rfl; intro i hi
    rw [origin_exp n l i (by simpa using hi)]; dsimp [a,b,E]; ring
  rw [hsum]
  change mass n*(E*_ + -1*(((compositions n 3).card:ℝ)*(E*(a*b)^((n:ℝ)/3)))) = _
  rw [mul_comm b a]
  linear_combination -(E*(a*b)^((n:ℝ)/3))*(mass_count n)

private theorem origin_xy (n : ℕ) (hn : 1 ≤ n) (x y : ℝ) :
    4*(n:ℝ)^2*(origin n).xy x y =
      Real.exp ((x+y)/2)*orderedZ n (iA (n:ℝ)⁻¹ x) (iB (n:ℝ)⁻¹ x y) 1 := by
  let a := iA (n:ℝ)⁻¹ x
  let b := iB (n:ℝ)⁻¹ x y
  let E := Real.exp ((x+y)/2)
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hterm (l i : ℕ) (hl : l ≤ n) (hi : i ≤ l) :
      4*(n:ℝ)^2*(originTerm n l i).xy x y =
        E*(((((n-l:ℕ):ℝ)-((l-i:ℕ):ℝ))^2-(i:ℝ)^2)*a^i*b^(l-i)) := by
    change 4*(n:ℝ)^2*((1/2-(l:ℝ)/n)*(1/2-((l-i:ℕ):ℝ)/n)*(originTerm n l i).val x y) = _
    rw [origin_exp n l i hi,Nat.cast_sub hl,Nat.cast_sub hi]
    dsimp only [a,b,E]
    field_simp; ring
  have hcent := origin_center n hn x y
  change (InteriorJet.rate (-1/6) (1/6)).val x y = E*(a*b)^((n:ℝ)/3) at hcent
  rw [orderedZ_eq]
  dsimp only [origin,InteriorJet.sub,InteriorJet.add,InteriorJet.smul,InteriorJet.sum]
  simp only [one_pow,mul_one,mul_add,mul_sum]
  congr 1
  · apply sum_congr rfl; intro l hl
    apply sum_congr rfl; intro i hi
    exact hterm l i (by simpa using hl) (by simpa using hi)
  · change 4*(n:ℝ)^2*(-1*(((compositions n 3).card:ℝ)*((-1/6)*(1/6)*(InteriorJet.rate (-1/6) (1/6)).val x y))) = _
    rw [hcent]
    dsimp only [a,b,E]
    ring

private theorem linear_val (n : ℕ) (hn : 1 ≤ n) {x y : ℝ} (h : Chart x y) :
    let e := (n:ℝ)⁻¹
    let he : 0 < e := inv_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    mass n*n^2*(interiorLinear e he).val x y =
      Real.exp ((x+y)/2)*deltaKernel n 3 ![iA e x,iB e x y,1] := by
  let e := (n:ℝ)⁻¹
  have he : 0 < e := inv_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hx : 0 < x := by linarith [h.1,h.2]
  have hL := (gapL_pos he hx).ne'
  have hM := (gapL_pos he h.1).ne'
  have hQ := (gapL_pos he (neg_pos.mpr h.2)).ne'
  have hd := interior_distinct n hn h
  change mass n*(n:ℝ)^2*(interiorLinear e he).val x y = _
  dsimp only [interiorLinear,InteriorJet.mul,InteriorJet.ofX,InteriorJet.ofQ,InteriorJet.ofBeta,
    invEll,prefactor]
  change gapL e x*gapL e (x+y)*gapL e (-y)*_ = mass n*(n:ℝ)^2*(iD e he).val x y at hd
  calc
    _ = (mass n*(n:ℝ)^2*(iD e he).val x y) *
        (Real.exp ((x+y)/2)/(gapL e x*gapL e (x+y)*gapL e (-y))) := by ring
    _ = _ := by rw [← hd]; field_simp [hL,hM,hQ]

theorem interiorZ_pos (n : ℕ) (hn : 1 ≤ n) {x y : ℝ} (h : Chart x y) :
    let e := (n:ℝ)⁻¹
    let he : 0 < e := inv_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    0 < interiorZ4 e he (x+y) (-y) := by
  let e := (n:ℝ)⁻¹
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have he : 0 < e := inv_pos.mpr hnp
  let F := interiorLinear e he
  have eq : ∀ x y, Chart x y → (origin n).val x y = (F.smul ((n:ℝ)^2)).val x y := by
    intro X Y hC
    apply (mul_right_inj' (mass_pos n).ne').mp
    rw [origin_val n hn,← linear_val n hn hC]
    change _ = mass n*((n:ℝ)^2*(interiorLinear e he).val X Y)
    ring
  have hv := InteriorJet.xy_eq eq x y h
  have ht := interior_order e he h
  have hp := mul_pos (Real.exp_pos ((x+y)/2)) (orderedZ_pos n hn ht.1.le ht.2.1 ht.2.2)
  rw [← origin_xy n hn x y,hv] at hp
  change 0 < 4*(n:ℝ)^2*((n:ℝ)^2*F.xy x y) at hp
  have hh : 0 < F.xy x y := pos_of_mul_pos_right (pos_of_mul_pos_right hp (by positivity)) (by positivity)
  rw [show F.xy x y = _ from interior_linear_xy e he h] at hh
  have hden : 0 < 4*gapL e x^2*gapL e (x+y)^3*gapL e (-y)^2 := by
    have hx := gapL_pos he (show 0 < x by linarith [h.1,h.2])
    have hb := gapL_pos he h.1
    have hq := gapL_pos he (neg_pos.mpr h.2)
    positivity
  exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right hden).mp hh) (Real.exp_pos _).le

private theorem hpos_int (n : ℕ) (hn : 1 ≤ n) (u : ℝ) (hu : 0 < u) :
    let e := (n:ℝ)⁻¹
    let he : 0 < e := inv_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    0 < (boundaryH e he).val u := by
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have he := inv_pos.mpr hnp
  have hb : iA (n:ℝ)⁻¹ u < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos he) hu)
  have hp := mul_pos (sq_pos_of_pos (gapL_pos he hu)) (kernel_diagonal_pos n hn (Real.exp_pos _).le hb)
  change 0 < gapL (n:ℝ)⁻¹ u ^ 2 * deltaKernel n 3 ![iA (n:ℝ)⁻¹ u,iA (n:ℝ)⁻¹ u,1] at hp
  rw [interior_diag n hn u] at hp
  exact pos_of_mul_pos_right hp (mul_nonneg (mass_pos n).le (sq_nonneg _))

private theorem root_val (n : ℕ) (hn : 1 ≤ n) {x y : ℝ} (h : Chart x y) :
    let e := (n:ℝ)⁻¹
    let he : 0 < e := inv_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    let a := iA e x
    let b := iB e x y
    mass n*(n:ℝ)^2*(interiorRoot e he (hpos_int n hn)).val x y =
      Real.exp ((x+y)/2)*Real.sqrt (deltaKernel n 3 ![a,a,1]*deltaKernel n 3 ![b,b,1]) := by
  let e := (n:ℝ)⁻¹
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have he : 0 < e := inv_pos.mpr hn'
  have hx : 0 < x := by linarith [h.1,h.2]
  let K := mass n*(n:ℝ)^2
  have hk : 0 < K := mul_pos (mass_pos n) (sq_pos_of_pos hn')
  have hdiag (u : ℝ) (hu : 0 < u) :
      deltaKernel n 3 ![iA e u,iA e u,1] = K*(boundaryH e he).val u/gapL e u^2 :=
    (eq_div_iff (pow_ne_zero _ (gapL_pos he hu).ne')).mpr ((mul_comm ..).trans (interior_diag n hn u))
  let b := x+y
  change K*(interiorRoot e he _).val x y = _*Real.sqrt (deltaKernel n 3 ![iA e x,iA e x,1]*
    deltaKernel n 3 ![iA e b,iA e b,1])
  rw [hdiag x hx,hdiag b h.1,show K*(boundaryH e he).val x/gapL e x^2*
    (K*(boundaryH e he).val b/gapL e b^2) = K^2*((boundaryH e he).val x*(boundaryH e he).val b)/
        (gapL e x*gapL e b)^2 by ring]
  rw [Real.sqrt_div (mul_nonneg (sq_nonneg _) (mul_nonneg (hpos_int n hn _ hx).le (hpos_int n hn _ h.1).le)),
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hk.le, Real.sqrt_mul (hpos_int n hn _ hx).le,
    Real.sqrt_sq (mul_pos (gapL_pos he hx) (gapL_pos he h.1)).le]
  dsimp only [interiorRoot,InteriorJet.mul,InteriorJet.ofX,InteriorJet.ofBeta,Jet.mul,Jet.sqrt,prefactor,invEll,b]
  ring

private theorem physical_profile (n : ℕ) (hn : 1 ≤ n) {c s t : ℝ} (hc : 0 < c) (hs : c < s) (ht : s < t) :
    let e := (n:ℝ)⁻¹
    let he : 0 < e := inv_pos.mpr (by exact_mod_cast (by omega : 0 < n))
    let F := ((interiorLinear e he).sub (interiorRoot e he (hpos_int n hn))).smul (mass n*(n:ℝ)^2)
    upperF n c s t = F.val (logGap n c t) (-logGap n c s) := by
  let e := (n:ℝ)⁻¹
  let x := logGap n c t
  let y := -logGap n c s
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have he : 0 < e := inv_pos.mpr hn'
  have hsp := hc.trans hs
  have htp := hsp.trans ht
  have hbeta : x+y = logGap n s t := by dsimp [x,y,logGap]; ring
  have hchart : Chart x y := ⟨hbeta ▸ logGap_pos hn hsp ht,neg_neg_of_pos (logGap_pos hn hc hs)⟩
  have hlog (a : ℝ) (ha : 0 < a) : -e*logGap n a t = Real.log a-Real.log t := by
    unfold logGap; dsimp [e]; field_simp; ring
  have hA : iA e x = c/t := by dsimp only [x,iA]; rw [hlog c hc,Real.exp_sub,Real.exp_log hc,Real.exp_log htp]
  have hB : iB e x y = s/t := by
    unfold iB; rw [hbeta,hlog s hsp,Real.exp_sub,Real.exp_log hsp,Real.exp_log htp]
  have hscale := upperF_scale n htp (div_nonneg hc.le htp.le) (div_nonneg hsp.le htp.le) zero_le_one
  have h₁ : t*(c/t) = c := by field_simp
  have h₂ : t*(s/t) = s := by field_simp
  rw [h₁,h₂,mul_one] at hscale
  have hden : (s/t)^((n:ℝ)/2) = (Real.exp ((x+y)/2))⁻¹ := by
    rw [Real.rpow_def_of_pos (div_pos hsp htp),Real.log_div hsp.ne' htp.ne', ← Real.exp_neg,hbeta,logGap]
    congr 1; ring
  rw [hscale]
  change (deltaKernel n 3 ![c/t,s/t,1] - Real.sqrt (deltaKernel n 3 ![c/t,c/t,1]*deltaKernel n 3 ![s/t,s/t,1])) /
    ((s/t)*1)^((n:ℝ)/2) = mass n*(n:ℝ)^2*((interiorLinear e he).val x y +
      -1*(interiorRoot e he (hpos_int n hn)).val x y)
  rw [mul_one,hden,div_inv_eq_mul,← hA,← hB]
  linear_combination -(linear_val n hn hchart) + (root_val n hn hchart)

theorem mixedAt_of_uniform_interior (n : ℕ) (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c)
    (cert : ∀ β q, 0 < β → 0 < q →
      0 ≤ uniformInteriorSquare (n:ℝ)⁻¹
        (inv_pos.mpr (show 0 < (n:ℝ) by exact_mod_cast (by omega : 0 < n))) β q) : mixedAt n c := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  let e := (n:ℝ)⁻¹
  have he : 0 < e := inv_pos.mpr hn'
  let F := ((interiorLinear e he).sub (interiorRoot e he (hpos_int n hn))).smul (mass n*(n:ℝ)^2)
  apply mixedAt_of_chart hn hc F
  · exact fun _ _ hs ht => physical_profile n hn hc hs ht
  · intro x y h
    have hxy := interior_curvature_of_square e he (hpos_int n hn) h (interiorZ_pos n hn h).le
      (cert _ _ h.1 (neg_pos.mpr h.2))
    change 0 ≤ mass n*(n:ℝ)^2*(_ + -1*_)
    apply mul_nonneg (mul_nonneg (mass_pos n).le (sq_nonneg _))
    linarith only [hxy]

end
end RefinedBMV.AllNCubic
