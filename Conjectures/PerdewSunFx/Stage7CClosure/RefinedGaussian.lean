import Stage7CClosure.RefinedEval
import Stage7CClosure.LagMajorant
import Stage7CClosure.TailBounds

noncomputable section
namespace Stage7C.Dyad
open PerdewSunSchurPSD6
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1024

theorem Up.restrict {x y : ℝ} {n : ℕ} (h : Up x n) (hy : 0 ≤ y) (he : y ≤ x) :
    Up y n := ⟨hy,he.trans h.2⟩

theorem Up.powUp {x : ℝ} {m : ℕ} (h : Up x m) (n : ℕ) : Up (x^n) (powUp m n) := by
  induction n with
  | zero => simp [Up, Dyad.powUp, val, div_self dpos.ne']
  | succ n ih => rw [pow_succ,Dyad.powUp]; exact ih.mul h

theorem Lo.taper {x : ℝ} {a : ℕ} (hx : Lo x a) : Up (Real.exp (-x)) (taper a) := by
  unfold Dyad.taper
  split
  · rename_i h
    simpa only [decay, ite_eq_left h] using hx.exp
  let t := val a / 2^18
  have ht : 0 ≤ t := div_nonneg (nn a) (by positivity)
  have h0 : Up (Real.exp (-t)) (up (D*D*2^18) (D*2^18+a)) := by
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [Real.exp_neg]
    refine (inv_anti₀ (by positivity : 0 < t+1) (Real.add_one_le_exp t)).trans ?_
    have hd := dpos
    have hu := up_spec (D*D*2^18) (D*2^18+a) (by push_cast; positivity)
    generalize up (D*D*2^18) (D*2^18+a) = q at hu ⊢
    push_cast at hu
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    unfold t val
    field_simp
    linarith only [hu]
  have hs := (sq_exp h0 18).2
  rw [show t * 2^18 = val a by unfold t; ring] at hs
  exact ⟨(Real.exp_pos _).le,(Real.exp_le_exp.mpr (neg_le_neg hx)).trans hs⟩

def lagZero (n : ℕ) := (coeffN n 0 : ℝ) / 4096
def gauss (p u : ℝ) := s6Pi32 p * Real.exp (-(p*u^2/2))

theorem zero_cap (n : ℕ) : Up (lagZero n) (lagCap n) := by
  refine ⟨by unfold lagZero; positivity, le_of_eq ?_⟩
  norm_num [val, D, lagZero, lagCap]
  ring

theorem single_le {p : ℝ} (hp : 0 < p) (u : ℝ) {k : ℕ} (hk : k ≤ 12) :
    |hermiteSingle6 p k u| ≤ lagZero k * gauss p u := by
  change |s6Pi32 p * _ * _| ≤ _
  have hv := s6Pi32_nonneg hp.le
  rw [abs_mul, abs_mul, abs_of_nonneg hv, abs_of_pos (Real.exp_pos _)]
  have hx := lag_majorant k hk (by positivity : 0 ≤ p*u^2)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hv)
    (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, mul_assoc, ← Real.exp_add, show p*u^2/2 + -(p*u^2) = -(p*u^2/2) by ring]
  unfold lagZero gauss
  ring

theorem contact_up (i : Fin 8) :
    Up (∑ k : Fin 7, E (some (i,k)) none * lagZero k.val) (contact i.val) := by
  apply Up.sum
  intro k
  have hh := each_lt (each_lt weights_ok i.isLt) k.isLt
  rw [Bool.and_eq_true] at hh
  exact ((e_up (some (i,k)) none).mul (zero_cap _)).weaken (of_decide_eq_true hh.1)

theorem weighted_up (i j : Fin 8) (k l : Fin 7) :
    Up (E (some (i,k)) (some (j,l)) * lagZero (k.val+l.val))
      (radialWeight (here i.val k.val) (here j.val l.val)) := by
  have hh := each_lt (each_lt weights_ok i.isLt) k.isLt
  rw [Bool.and_eq_true] at hh
  have hx := each_lt (each_lt hh.2 j.isLt) l.isLt
  exact ((e_up (some (i,k)) (some (j,l))).mul (zero_cap _)).weaken (of_decide_eq_true hx)

theorem ratio_mono {x s t : ℝ} (hx : 0 < x) (hs : 0 ≤ s) (h : s ≤ t) :
    s / (x+s) ≤ t / (x+t) := by
  rw [div_le_div_iff₀ (by positivity) (add_pos_of_pos_of_nonneg hx (hs.trans h))]
  linarith only [mul_le_mul_of_nonneg_left h hx.le]

theorem interaction_up (i j : Fin 8) {a b : ℕ} {t : ℝ} (ha : 0 < val a)
    (ht : val a < t) (ht' : t ≤ val b) :
    let x := rateE i
    let y := rateE j * t^2
    Up (∑ k : Fin 7, ∑ l : Fin 7, E (some (i,k)) (some (j,l)) * lagZero (k.val+l.val) *
      ((y/(x+y))^k.val * (x/(x+y))^l.val)) (interaction a b i j) := by
  have hx : 0 < rateE i := certificate.p_pos i
  have hy : 0 < rateE j := certificate.p_pos j
  have hp := ha.trans ht
  have hn (v : ℕ) : 0 < val (p i.val + lowMul (p j.val) (lsq v)) := by
    rw [val, Nat.cast_add, add_div]
    exact add_pos_of_pos_of_nonneg ((p_eq i).symm ▸ hx : 0 < val (p i.val)) (nn _)
  have hr := (((p_up j).mul (exact_up b).two).div
    ((p_lo i).add ((p_lo j).mul (exact_lo b).two)) (hn b)).restrict
    (by positivity) (ratio_mono hx (by positivity : 0 ≤ rateE j * t^2)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le ht' 2) hy.le))
  have hs := ((p_up i).div ((p_lo i).add ((p_lo j).mul (exact_lo a).two)) (hn a)).restrict
    (by positivity : 0 ≤ rateE i / (rateE i + rateE j * t^2))
    (div_le_div_of_nonneg_left hx.le (by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le ht.le 2) hy.le)))
  exact Up.sum fun k => Up.sum fun l =>
    (weighted_up i j k l).mul ((hr.powUp k.val).mul (hs.powUp l.val))

theorem gauss_up {x u : ℝ} {v w c : ℕ} (hv : Up (s6Pi32 x) v) (hw : Lo x w)
    (hc : val c ≤ u) : Up (gauss x u) (mul v (taper (half (lowMul w (lsq c))))) :=
  hv.mul (half_lo (hw.mul (Lo.two (show Lo u c from hc)))).taper

theorem composite_up (i j : Fin 8) {a b c : ℕ} {t u : ℝ} (ha : 0 < val a)
    (ht : val a < t) (ht' : t ≤ val b) (hu : val c ≤ u) :
    let f := lowDiv (lowMul (lowMul (p i) (p j)) (lsq a)) (p i + mul (p j) (sq a))
    Up (gauss (rateE i * (rateE j*t^2) / (rateE i + rateE j*t^2)) u)
      (mul (min (prefactor i) (mul (prefactor j) (cube b))) (taper (half (lowMul f (lsq c))))) := by
  have hx : 0 < rateE i := certificate.p_pos i
  have hy : 0 < rateE j := certificate.p_pos j
  have hp := ha.trans ht
  apply gauss_up _ _ hu
  · have h1 : rateE i * (rateE j*t^2) / (rateE i + rateE j*t^2) ≤
        min (rateE i) (rateE j * val b^2) := by
      refine le_min ?_ (le_trans ?_ (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hp.le ht' 2) hy.le))
      · rw [div_le_iff₀ (by positivity)]; nlinarith only [sq_nonneg (rateE i)]
      · rw [div_le_iff₀ (by positivity)]; nlinarith only [sq_nonneg (rateE j*t^2)]
    refine (min_pref i j (hp.trans_le ht')).restrict (s6Pi32_nonneg (by positivity)) ?_
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right h1 Real.pi_pos.le) (by norm_num)
  · refine le_trans ((((p_lo i).mul (p_lo j)).mul (exact_lo a).two).div
      ((p_up i).add ((p_up j).mul (exact_up a).two)) (by positivity)) ?_
    rw [mul_assoc, mul_div_assoc, mul_div_assoc (rateE i)]
    exact mul_le_mul_of_nonneg_left (ratio_mono hx (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le ht.le 2) hy.le)) hx.le

end Stage7C.Dyad
