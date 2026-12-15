import BoundaryRates

namespace RefinedBMV.AllNCubic
open Set SparseTerm

noncomputable section

private abbrev L : ℝ := 61/3
private abbrev lo : ℝ := L-6/36

def baseLoss (r u d : ℕ) : ℝ := ((r:ℝ)-2)/3+(1/36:ℝ)*min 0 ((u:ℝ)-((6-d:ℕ):ℝ))
def tailRatio (r u d : ℕ) : ℝ := 1-baseLoss r u d/L

def momentRatio (k r u d : ℕ) : ℝ :=
  (tailRatio r u d)^(k-max d 6) * (L^(6-d)/lo^(d-6)) *
    (if d ≤ 6 then ((k-d).descFactorial (6-d):ℝ)⁻¹ else ((k-6).descFactorial (d-6):ℝ))

def axisMoment (N : ℝ) (k r u d : ℕ) := ((k.descFactorial d:ℕ):ℝ) *
  cubeMean d (fun x => (21-(r:ℝ)/3-((u:ℝ)+x)/N)^(k-d)) 0

theorem raw_axis (N : ℝ) (hN : 0 < N) (k : ℕ) (p : Powers) (hd : p.gap ≤ k) (he : p.eps ≤ p.gap) :
    N^(p.gap-p.eps) * finiteDiff p.gap (fun t => (21-(p.rate:ℝ)/3-t/N)^k) p.step =
    N⁻¹^p.eps * axisMoment N k p.rate p.step p.gap := by
  have hdiff := finiteDiff_moment p.gap (k-p.gap) (21-(p.rate:ℝ)/3) N⁻¹ (p.step:ℝ)
  rw [Nat.sub_add_cancel hd] at hdiff
  simp only [← div_eq_inv_mul] at hdiff
  rw [hdiff,axisMoment,pow_sub₀ N hN.ne' he,inv_pow,inv_pow]
  have tr (d j : ℕ) (x : ℝ) :
      cubeMean d (fun u => (21-(p.rate:ℝ)/3-u/N)^j) x =
      cubeMean d (fun u => (21-(p.rate:ℝ)/3-(x+u)/N)^j) 0 := by
    simpa only [zero_add,add_zero,add_comm] using cubeMean_shift d (fun u => (21-(p.rate:ℝ)/3-u/N)^j) 0 x
  rw [tr]
  field_simp [hN.ne']

private theorem point_data (N : ℝ) (hN : 36 ≤ N) (r u d : ℕ) (hloss : 0 ≤ baseLoss r u d)
    (hbase : 0 < 21-(r:ℝ)/3-((u:ℝ)+d)/36)
    (x : ℝ) (hx : x ∈ Icc 0 ((min d 6:ℕ):ℝ))
    (U : ℝ) (hU : U ∈ Icc x (x+((d-min d 6:ℕ):ℝ)))
    (V : ℝ) (hV : V ∈ Icc x (x+((6-min d 6:ℕ):ℝ))) :
    let A := 21-(r:ℝ)/3-((u:ℝ)+U)/N
    let B := L-V/N
    0 ≤ A ∧ A ≤ tailRatio r u d*B ∧ A ≤ L ∧ lo ≤ B := by
  dsimp only
  have hn : 0 < N := by linarith
  have he : 0 ≤ N⁻¹ := (inv_pos.mpr hn).le
  have he' : N⁻¹ ≤ (1/36:ℝ) := by rw [one_div]; exact inv_anti₀ (by norm_num) hN
  have h₁ : U ≤ (d:ℝ) := by
    have hh := hU.2
    rw [Nat.cast_sub (min_le_left ..)] at hh
    linarith [hx.2]
  have h₂ : V ≤ 6 := by
    have hh := hV.2
    rw [Nat.cast_sub (min_le_right ..)] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith [hx.2]
  have hu₀ := hx.1.trans hU.1
  have hv₀ := hx.1.trans hV.1
  have hdiff : (u:ℝ)+U-V ≥ (u:ℝ)-((6-d:ℕ):ℝ) := by
    have hh := hV.2
    have hid : 6-min d 6 = 6-d := by omega
    rw [hid] at hh; linarith [hU.1]
  let m := min 0 ((u:ℝ)-((6-d:ℕ):ℝ))
  have hm : m ≤ 0 := min_le_left .. 
  have hm' : m ≤ (u:ℝ)+U-V := (min_le_right ..).trans hdiff
  have hgap : baseLoss r u d ≤ (L-V/N)-(21-(r:ℝ)/3-((u:ℝ)+U)/N) := by
    unfold baseLoss
    change _ + (1/36:ℝ)*m ≤ _
    simp only [div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_right hm' he,mul_le_mul_of_nonpos_right he' hm]
  have hbn : L-V/N ≤ L := by linarith [div_nonneg hv₀ hn.le]
  have hlo : lo ≤ L-V/N := by
    rw [div_eq_mul_inv]
    nlinarith [mul_le_mul h₂ he' he (by norm_num : (0:ℝ) ≤ 6)]
  have ha : 0 ≤ 21-(r:ℝ)/3-((u:ℝ)+U)/N := by
    simp only [div_eq_mul_inv] at hbase ⊢
    have h := mul_le_mul (add_le_add_left h₁ (u:ℝ)) he' he (by positivity)
    nlinarith
  refine ⟨ha,?_,by linarith,hlo⟩
  unfold tailRatio
  have h := mul_le_mul_of_nonneg_left hbn hloss
  dsimp only [L] at *
  nlinarith

private theorem moment_at_order (N : ℝ) (hN : 36 ≤ N) (k r u d : ℕ) (hd : max d 6 ≤ k)
    (hloss : 0 ≤ baseLoss r u d) (hr : 0 ≤ tailRatio r u d)
    (hbase : 0 < 21-(r:ℝ)/3-((u:ℝ)+d)/36) :
    axisMoment N k r u d ≤ momentRatio k r u d * axisMoment N k 2 0 6 := by
  let A (x : ℝ) := 21-(r:ℝ)/3-((u:ℝ)+x)/N
  let B (x : ℝ) := L-x/N
  let ρ := tailRatio r u d
  let R := ρ^(k-max d 6)*(L^(6-d)/lo^(d-6))
  have hm : cubeMean d (fun x => (A x)^(k-d)) 0 ≤ R*cubeMean 6 (fun x => (B x)^(k-6)) 0 := by
    have h := coupled_cubeMean (min d 6) (d-min d 6) (6-min d 6)
      (f := fun x => (A x)^(k-d)) (g := fun x => (B x)^(k-6))
      (by dsimp [A]; fun_prop) (by dsimp [B]; fun_prop) R 0
    simp only [Nat.add_sub_of_le (min_le_left d 6),Nat.add_sub_of_le (min_le_right d 6),zero_add] at h
    apply h
    intro x hx U hU V hV
    obtain ⟨ha,hab,hau,hbl⟩ := point_data N hN r u d hloss hbase x hx U hU V hV
    have h := moment_power_ratio hd ha (show 0 ≤ B V by exact (by norm_num : (0:ℝ) ≤ lo).trans hbl)
      hr hab hau (by norm_num : 0 < lo) hbl
    simpa [R,ρ,A,B,div_eq_mul_inv,mul_assoc] using h
  have hfac : (k.descFactorial d:ℝ) * R = momentRatio k r u d * (k.descFactorial 6:ℝ) := by
    unfold momentRatio
    change _ = R*_ * _
    by_cases h : d ≤ 6
    · simp only [h,ite_true]
      have eqn := Nat.descFactorial_mul_descFactorial (n := k) h
      have hpos : ((k-d).descFactorial (6-d):ℝ) ≠ 0 := by
        exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : 6-d ≤ k-d)).ne'
      rw [← eqn, Nat.cast_mul]
      field_simp
    · simp only [h,ite_false]
      have eqn := Nat.descFactorial_mul_descFactorial (n := k) (by omega : 6 ≤ d)
      rw [← eqn,Nat.cast_mul]
      ring
  have hbound := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) (k.descFactorial d))
  rw [← mul_assoc,hfac,mul_assoc] at hbound
  norm_num only [axisMoment,A,B,L,Nat.cast_ofNat,Nat.cast_zero,zero_add,show (21:ℝ)-2/3 = 61/3 by norm_num] at *
  exact hbound

private theorem ratio_at_tail {K k r u d : ℕ} (hk : K ≤ k) (hd : max d 6 ≤ K)
    (hr : 0 ≤ tailRatio r u d) (hr' : tailRatio r u d ≤ 1)
    (hstep : 6 < d → tailRatio r u d*((K:ℝ)-5) ≤ (K:ℝ)-d+1) :
    momentRatio k r u d ≤ momentRatio K r u d := by
  let ρ := tailRatio r u d
  let F := L^(6-d)/lo^(d-6)
  have hF : 0 ≤ F := by dsimp [F,lo,L]; positivity
  unfold momentRatio
  by_cases hd6 : d ≤ 6
  · simp only [hd6,ite_true,max_eq_right hd6]
    have hpow : ρ^(k-6) ≤ ρ^(K-6) := pow_le_pow_of_le_one hr hr' (by omega)
    have hfall : ((K-d).descFactorial (6-d):ℝ) ≤ (k-d).descFactorial (6-d) := by
      exact_mod_cast Nat.descFactorial_le (6-d) (by omega : K-d ≤ k-d)
    have hp : (0:ℝ) < (K-d).descFactorial (6-d) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (by omega : 6-d ≤ K-d)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hpow hF) (inv_anti₀ hp hfall)
      (by positivity) (mul_nonneg (pow_nonneg hr _) hF)
  · have h6 : 6 < d := by omega
    simp only [hd6,ite_false,max_eq_left h6.le]
    have hcast : ((K-6:ℕ):ℝ) = (K:ℝ)-6 := by rw [Nat.cast_sub (by omega : 6 ≤ K)]; norm_num
    have dcast : ((d-6:ℕ):ℝ) = (d:ℝ)-6 := by rw [Nat.cast_sub h6.le]; norm_num
    have h := falling_ratio_antitone (d := d-6) (K := K-6) hr hr' (by omega)
      (by rw [hcast,dcast]; linarith [hstep h6]) (k-6) (by omega)
    rw [show k-6-(d-6) = k-d by omega, show K-6-(d-6) = K-d by omega] at h
    calc
      _ = (((k-6).descFactorial (d-6):ℝ)*ρ^(k-d))*F := by dsimp [ρ,F]; ring
      _ ≤ (((K-6).descFactorial (d-6):ℝ)*ρ^(K-d))*F := mul_le_mul_of_nonneg_right h hF
      _ = _ := by dsimp [ρ,F]; ring

theorem axis_nonneg (N : ℝ) (hN : 36 ≤ N) (k r u d : ℕ)
    (hbase : 0 ≤ 21-(r:ℝ)/3-((u:ℝ)+d)/36) : 0 ≤ axisMoment N k r u d := by
  unfold axisMoment
  apply mul_nonneg (by positivity)
  conv_lhs => rw [← cubeMean_const d 0 0]
  apply cubeMean_mono d continuous_const (by fun_prop)
  intro x hx
  apply pow_nonneg
  have h : ((u:ℝ)+x)/N ≤ ((u:ℝ)+d)/36 := by
    apply div_le_div₀ (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) u])
      (by linarith [hx.2]) (by norm_num) hN
  linarith

theorem axis_lead_pos (N : ℝ) (hN : 36 ≤ N) {k : ℕ} (hk : 6 ≤ k) :
    0 < axisMoment N k 2 0 6 := by
  unfold axisMoment
  apply mul_pos (by exact_mod_cast Nat.descFactorial_pos.mpr hk)
  apply lt_of_lt_of_le (pow_pos (show 0 < lo by norm_num) (k-6))
  rw [← cubeMean_const 6 (lo^(k-6)) 0]
  apply cubeMean_mono 6 continuous_const (by fun_prop)
  intro x hx
  apply pow_le_pow_left₀ (by norm_num)
  have h : x/N ≤ 6/36 := div_le_div₀ (by norm_num) (by simpa using hx.2) (by norm_num) hN
  norm_num at h ⊢
  linarith

/-- Upper bound per negative monomial after coupling its gap factors with the lead monomial. -/
theorem charged_axis_le {N : ℝ} (hN : 36 ≤ N) (k r u d E : ℕ) (hk : 400 ≤ k)
    (hd : max d 6 ≤ 400) (hloss : 0 ≤ baseLoss r u d)
    (hr : 0 ≤ tailRatio r u d) (hbase : 0 < 21-(r:ℝ)/3-((u:ℝ)+d)/36)
    (hstep : 6 < d → tailRatio r u d*(400-5) ≤ 400-(d:ℝ)+1) :
    N⁻¹^E * axisMoment N k r u d ≤ ((1/36:ℝ)^E * momentRatio 400 r u d) * axisMoment N k 2 0 6 := by
  have hr' : tailRatio r u d ≤ 1 := by unfold tailRatio; linarith [div_nonneg hloss (by norm_num : 0 ≤ L)]
  have h := moment_at_order N hN k r u d (hd.trans hk) hloss hr hbase
  have hb := ratio_at_tail (K := 400) hk hd hr hr' hstep
  have hn : 0 < N := by linarith
  have he : N⁻¹ ≤ (1/36:ℝ) := by rw [one_div]; exact inv_anti₀ (by norm_num) hN
  have ha := axis_nonneg N hN k r u d hbase.le
  have hl := (axis_lead_pos N hN (by omega : 6 ≤ k)).le
  rw [mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (inv_pos.mpr hn).le he _)
    (h.trans (mul_le_mul_of_nonneg_right hb hl)) ha (by positivity)

end
end RefinedBMV.AllNCubic
