import PerdewSunSchurPSD6Cert.M1IntTailData

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section
open PerdewSunSchurPSD
namespace PerdewSunSchurPSD6Cert.HermiteTaylor

theorem weight_exp {z : ℝ} (hz : 0 ≤ z) (j : ℕ) :
    z^j * Real.exp (-z) ≤ (j:ℝ)^j * (3/8:ℝ)^j := by
  have h := joint_envelope j hz hz
  rw [max_eq_left (Nat.cast_nonneg _)] at h
  have h₁ : Real.exp (-1) ≤ 3/8 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [Real.exp_one_gt_d9]
  have h₂ := pow_le_pow_left₀ (Real.exp_pos _).le h₁ j
  rw [← Real.exp_nat_mul, mul_neg, mul_one] at h₂
  exact h.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))

theorem weighted_lag {z : ℝ} (hz : 0 ≤ z) (m : ℕ) (hm : m ≤ 4) :
    |z * (hermiteLaguerre m z * Real.exp (-z))| ≤ lagCap m := by
  have h (j : ℕ) := abs_le.mpr (And.intro
    ((neg_nonpos.mpr (show 0 ≤ (j:ℝ)^j * (3/8:ℝ)^j by positivity)).trans
      (mul_nonneg (pow_nonneg hz j) (Real.exp_pos (-z)).le)) (weight_exp hz j))
  have h₁ := abs_le.mp (h 1)
  have h₂ := abs_le.mp (h 2)
  have h₃ := abs_le.mp (h 3)
  have h₄ := abs_le.mp (h 4)
  have h₅ := abs_le.mp (h 5)
  norm_num at h₁ h₂ h₃ h₄ h₅
  rw [abs_le]
  interval_cases m <;> norm_num [lagCap,hermiteLaguerre] <;> constructor <;> linarith

theorem width_sqrt {p t : ℝ} (i : Fin 4) (ht : 0 < t)
    (hp : 0 ≤ p) (hb : p ≤ widths i * t^2) :
    Real.sqrt (p / Real.pi) / Real.pi ≤ widthCap i * t := by
  have hs : 0 ≤ widthCap i := by fin_cases i <;> norm_num [widthCap]
  have hw : widths i / 3 ≤ (widthCap i * 3)^2 := by
    fin_cases i <;> norm_num [widthCap,widths]
  have hpi : 3 ≤ Real.pi := by linarith [Real.pi_gt_d20]
  rw [div_le_iff₀ Real.pi_pos]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpi (by positivity))
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have h₁ := div_le_div_of_nonneg_left hp (by norm_num : (0:ℝ)<3) hpi
  refine h₁.trans ((div_le_div_of_nonneg_right hb (by norm_num)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg t)]

theorem single_tail {t p u : ℝ} (i : Fin 4) (ht : 0 < t) (hu : 0 < u)
    (hp : 0 ≤ p) (hb : p ≤ widths i*t^2) (m : ℕ) (hm : m ≤ 4) :
    |hermiteSingle p m u| ≤ (widthCap i * lagCap m) * (t / u^2) := by
  have hn := div_nonneg hp Real.pi_pos.le
  have h := mul_le_mul (width_sqrt i ht hp hb)
    (weighted_lag (mul_nonneg hp (sq_nonneg u)) m hm)
    (abs_nonneg _) ((show 0 ≤ Real.sqrt (p/Real.pi)/Real.pi by positivity).trans
      (width_sqrt i ht hp hb))
  rw [abs_mul (p*u^2), abs_of_nonneg (mul_nonneg hp (sq_nonneg u))] at h
  rw [hermiteSingle, show (3/2:ℝ) = 1+1/2 by norm_num, Real.rpow_add_of_nonneg hn
    (by norm_num) (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow,
    mul_assoc,abs_mul,abs_of_nonneg (show 0 ≤ p/Real.pi*Real.sqrt (p/Real.pi) by positivity),
    ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hu)]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

theorem mix_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x+y=1)
    (i j : Fin 3) : x^i.val * y^j.val ≤ mixCap i j := by
  have ha : x ≤ 1 := by linarith
  have hb : y ≤ 1 := by linarith
  have hc : x*y ≤ 1/4 := by nlinarith [sq_nonneg (x-y), congrArg (fun v => v^2) hs]
  have h₁ := mul_le_of_le_one_right (mul_nonneg hx hy) hb
  have h₂ := mul_le_of_le_one_right (mul_nonneg hx hy) ha
  have h₃ := pow_le_pow_left₀ (mul_nonneg hx hy) hc 2
  have h₄ := pow_le_one₀ (n:=2) hx ha
  have h₅ := pow_le_one₀ (n:=2) hy hb
  fin_cases i <;> fin_cases j <;> norm_num [mixCap,abs_of_nonneg hx,abs_of_nonneg hy] <;> linarith

theorem pair_tail {t u : ℝ} (i j : Index) (ht : 0 < t) (hu : 0 < u) :
    |hermitePair (widths i.1) (widths j.1*t^2) i.2 j.2 u| ≤
    (mixCap i.2 j.2 * (widthCap j.1 * lagCap (i.2.val+j.2.val))) * (t/u^2) := by
  let p := widths i.1
  let q := widths j.1*t^2
  have hp : 0 < p := (width_bounds _).1
  have hq : 0 < q := mul_pos (width_bounds _).1 (sq_pos_of_pos ht)
  have hd : 0 < p+q := by positivity
  have hv : p*q/(p+q) ≤ q := by rw [div_le_iff₀ hd]; nlinarith [sq_nonneg q]
  have h := mix_bound (div_nonneg hq.le hd.le) (div_nonneg hp.le hd.le)
    (by rw [← add_div,add_comm q,div_self hd.ne']) i.2 j.2
  have hm : 0 ≤ (q/(p+q))^i.2.val*(p/(p+q))^j.2.val := by positivity
  rw [hermitePair,abs_mul,abs_of_nonneg hm,mul_assoc (mixCap _ _)]
  exact mul_le_mul h (single_tail j.1 ht hu (by positivity) hv _ (by omega))
    (abs_nonneg _) (hm.trans h)

theorem scaled_weight {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    scaled t u ≤ 1150 * (t/u^2) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right sum_rows (by positivity : 0 ≤ t/u^2))
  rw [scaled, ← Finset.sum_add_distrib,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [tailRow,add_mul,Finset.sum_mul]
  apply add_le_add
  · apply (le_abs_self _).trans
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (single_tail i.1 ht hu
      (mul_nonneg (width_bounds _).1.le (sq_nonneg _)) le_rfl _ (by omega)) (abs_nonneg _)
  apply Finset.sum_le_sum
  intro j _
  apply (le_abs_self _).trans
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (pair_tail i j ht hu) (abs_nonneg _)

theorem scaled_tail {t u : ℝ} (ht : 0 < t) (hu : 64 ≤ u) :
    1/u+2*(scaled t u/t) ≤ alpha*(1+t) := by
  have hv := scaled_weight ht (show 0 < u by linarith)
  have h : scaled t u / t ≤ 1150/4096 := by
    rw [div_le_iff₀ ht]
    apply hv.trans
    have h₂ : 4096 ≤ u^2 := by nlinarith
    linarith only [div_le_div_of_nonneg_left ht.le (by norm_num) h₂]
  have h₁ : 1/u ≤ 1/64 := one_div_le_one_div_of_le (by norm_num) hu
  unfold alpha
  linarith

end PerdewSunSchurPSD6Cert.HermiteTaylor
