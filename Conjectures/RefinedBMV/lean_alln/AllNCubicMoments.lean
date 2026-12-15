import AllNCubicCore

set_option autoImplicit false

namespace RefinedBMV.AllNCubic
open Set

noncomputable section

private theorem cubeMean_congr (k : ℕ) {f g : ℝ → ℝ} (h : ∀ x, f x = g x) (a : ℝ) :
    cubeMean k f a = cubeMean k g a := by rw [funext h]

theorem cubeMean_add_dim (k d : ℕ) (f : ℝ → ℝ) (a : ℝ) :
    cubeMean (k+d) f a = cubeMean k (cubeMean d f) a := by
  induction k generalizing a with
  | zero => simp [cubeMean]
  | succ k ih => simp only [Nat.succ_add,cubeMean,ih]

/-- Couple the first k coordinates and integrate the remaining coordinates independently.
The shift interval in each side depends on the same sum of k coordinates. -/
theorem coupled_cubeMean (k d l : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (C a : ℝ)
    (h : ∀ x ∈ Icc a (a+k), ∀ u ∈ Icc x (x+d), ∀ v ∈ Icc x (x+l), f u ≤ C*g v) :
    cubeMean (k+d) f a ≤ C*cubeMean (k+l) g a := by
  rw [cubeMean_add_dim, cubeMean_add_dim, ← cubeMean_scale]
  apply cubeMean_mono _ (cubeMean_continuous hf _) (continuous_const.mul (cubeMean_continuous hg _))
  intro x hx
  change cubeMean d f x ≤ C*cubeMean l g x
  rw [← cubeMean_scale, ← cubeMean_const l (cubeMean d f x) x]
  apply cubeMean_mono _ continuous_const (continuous_const.mul hg)
  intro v hv
  change cubeMean d f x ≤ C*g v
  rw [← cubeMean_const d (C*g v) x]
  apply cubeMean_mono _ hf continuous_const
  exact fun u hu => h x hx u hu v hv

theorem cubeMean_shift (d : ℕ) (f : ℝ → ℝ) (a r : ℝ) :
    cubeMean d f (a+r) = cubeMean d (fun x => f (x+r)) a := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    simp only [cubeMean]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [show a+r+t = a+t+r by ring, ih]

private theorem cubeMean_sub (d : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (a : ℝ) :
    cubeMean d (fun x => f x-g x) a = cubeMean d f a-cubeMean d g a := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    simp only [cubeMean,ih]
    exact intervalIntegral.integral_sub
      (((cubeMean_continuous hf d).comp (continuous_const.add continuous_id)).intervalIntegrable ..)
      (((cubeMean_continuous hg d).comp (continuous_const.add continuous_id)).intervalIntegrable ..)

def finiteDiff : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, x => f x
  | d+1, f, x => finiteDiff d f x - finiteDiff d f (x+1)

private theorem pow_diff (j : ℕ) (A e x : ℝ) :
    (A-e*x)^(j+1)-(A-e*(x+1))^(j+1) =
    (j+1:ℝ)*e*cubeMean 1 (fun u => (A-e*u)^j) x := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => -(A-e*(x+t))^(j+1))
      (((j:ℝ)+1)*e*(A-e*(x+t))^j) t := by
    apply ((((hasDerivAt_const t A).sub (((hasDerivAt_id t).const_add x).const_mul e)).pow (j+1)).neg).congr_deriv
    simp
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => hd t) (by apply Continuous.intervalIntegrable; fun_prop)
  rw [intervalIntegral.integral_const_mul] at h
  simpa [cubeMean,sub_eq_add_neg,add_comm] using h.symm

/-- The d-th finite difference of an order-(j+d) power is an integral of a j-th
power over exactly d shared coordinates. No limit in epsilon is needed. -/
theorem finiteDiff_moment (d j : ℕ) (A e x : ℝ) :
    finiteDiff d (fun u => (A-e*u)^(j+d)) x =
      ((j+d).descFactorial d : ℝ) * e^d * cubeMean d (fun u => (A-e*u)^j) x := by
  induction d generalizing x j with
  | zero => simp [finiteDiff,cubeMean]
  | succ d ih =>
    rw [show j+(d+1) = j+1+d by omega, finiteDiff, ih, ih, ← mul_sub]
    rw [cubeMean_shift d _ x 1, ← cubeMean_sub d (by fun_prop) (by fun_prop)]
    rw [cubeMean_congr d (fun u => pow_diff j A e u), cubeMean_scale,
      ← cubeMean_add_dim d 1]
    have hfac := Nat.descFactorial_succ (j+1+d) d
    rw [show j+1+d-d = j+1 by omega] at hfac
    rw [hfac, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

/-- Pointwise comparison under a shared coupling of the minimum number of coordinates. -/
theorem moment_power_ratio {k d h : ℕ} (hk : max d h ≤ k) {x y ρ U L : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hρ : 0 ≤ ρ) (hr : x ≤ ρ*y)
    (hu : x ≤ U) (hl : 0 < L) (hly : L ≤ y) :
    x^(k-d) ≤ (ρ^(k-max d h) * U^(h-d)/L^(d-h)) * y^(k-h) := by
  by_cases hd : d ≤ h
  · rw [max_eq_right hd, Nat.sub_eq_zero_of_le hd, pow_zero,div_one]
    rw [show k-d = (k-h)+(h-d) by omega,pow_add]
    have h₁ := pow_le_pow_left₀ hx hr (k-h)
    have h₂ := pow_le_pow_left₀ hx hu (h-d)
    rw [mul_pow] at h₁
    calc
      _ ≤ (ρ^(k-h)*y^(k-h))*U^(h-d) := mul_le_mul h₁ h₂ (pow_nonneg hx _) (by positivity)
      _ = _ := by ring
  · have hle : h ≤ d := by omega
    rw [max_eq_left hle,Nat.sub_eq_zero_of_le hle,pow_zero,mul_one]
    rw [show k-h = (k-d)+(d-h) by omega,pow_add]
    have h₁ := pow_le_pow_left₀ hx hr (k-d)
    have h₂ := pow_le_pow_left₀ hl.le hly (d-h)
    rw [mul_pow] at h₁
    apply h₁.trans
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hl _)]
    calc
      _ ≤ (ρ^(k-d)*y^(k-d))*y^(d-h) := by gcongr
      _ = _ := by ring

theorem falling_ratio_antitone {d K : ℕ} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hd : d ≤ K)
    (h : r*((K:ℝ)+1) ≤ (K:ℝ)+1-d) :
    ∀ j ≥ K, (j.descFactorial d:ℝ)*r^(j-d) ≤ (K.descFactorial d:ℝ)*r^(K-d) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    apply le_trans _ ih
    have hjd : d ≤ j := hd.trans hj
    have hpos : (0:ℝ) < j+1-d := by
      have hle : (d:ℝ) ≤ j := by exact_mod_cast hjd
      linarith
    have hs : r*((j:ℝ)+1) ≤ (j:ℝ)+1-d := by
      have hij : (K:ℝ) ≤ j := by exact_mod_cast hj
      nlinarith [mul_nonneg (sub_nonneg.mpr hr') (sub_nonneg.mpr hij)]
    have id := Nat.succ_descFactorial j d
    have hid : ((j:ℝ)+1-d)*((j+1).descFactorial d:ℝ) = ((j:ℝ)+1)*(j.descFactorial d:ℝ) := by
      have hid := congrArg (fun t : ℕ => (t:ℝ)) id
      simpa only [Nat.cast_mul,Nat.cast_sub (by omega : d ≤ j+1),Nat.cast_succ] using hid
    rw [show j+1-d = j-d+1 by omega,pow_succ]
    apply (mul_le_mul_iff_right₀ hpos).mp
    calc
      _ = (r*((j:ℝ)+1))*((j.descFactorial d:ℝ)*r^(j-d)) := by
        linear_combination r*r^(j-d)*hid
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)


/-- Raise the number of gap factors by one, paying B/(j+1)+ε after dividing
by the next falling-factorial factor. This estimate is uniform at ε=0. -/
theorem raise_integral_degree (j : ℕ) {B ε : ℝ} (hb : 0 < B) (he : 0 ≤ ε) (heB : ε ≤ B) :
    B^(j+1) ≤ (B+((j:ℝ)+1)*ε) * cubeMean 1 (fun t => (B-ε*t)^j) 0 := by
  rcases he.eq_or_lt with rfl | he
  · simp [cubeMean,pow_succ,mul_comm]
  have hx : 0 ≤ ε/B := div_nonneg he.le hb.le
  have hx' : ε/B ≤ 1 := (div_le_one hb).mpr heB
  have h := degree_raising hx hx' (j+1)
  have hid : 1-ε/B = (B-ε)/B := by field_simp
  rw [hid,div_pow] at h
  push_cast at h
  have hh : (B-ε)^(j+1)*(B+((j:ℝ)+1)*ε) ≤ B^(j+1)*B := by
    have hpos : 0 < 1+((j:ℝ)+1)*(ε/B) := by positivity
    rw [le_div_iff₀ hpos] at h
    field_simp [hb.ne'] at h
    nlinarith only [h]
  have hdiff := pow_diff j B ε 0
  simp only [mul_zero,sub_zero,zero_add,mul_one] at hdiff
  apply (mul_le_mul_iff_right₀ (mul_pos (by positivity : 0 < (j:ℝ)+1) he)).mp
  calc
    _ ≤ (B+((j:ℝ)+1)*ε) * (B^(j+1)-(B-ε)^(j+1)) := by nlinarith only [hh]
    _ = _ := by rw [hdiff]; ring

end
end RefinedBMV.AllNCubic
