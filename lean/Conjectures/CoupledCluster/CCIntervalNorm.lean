import Conjectures.CoupledCluster.CCMajorant
import Conjectures.CoupledCluster.CCFullCCSDTopology

set_option autoImplicit false

namespace W4_CoupledCluster.CCIntervalNorm

structure RatInterval where
  lo : ℚ
  hi : ℚ
  le : lo ≤ hi
  deriving Repr

namespace RatInterval

def Mem (x : ℝ) (I : RatInterval) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def Subset (I J : RatInterval) : Prop := J.lo ≤ I.lo ∧ I.hi ≤ J.hi

theorem mem_mono {I J : RatInterval} {x : ℝ} (h : I.Subset J) (hx : I.Mem x) : J.Mem x :=
  ⟨le_trans (by exact_mod_cast h.1) hx.1, le_trans hx.2 (by exact_mod_cast h.2)⟩

theorem subset_refl (I : RatInterval) : I.Subset I := ⟨le_rfl, le_rfl⟩

theorem subset_trans {I J K : RatInterval} (h : I.Subset J) (g : J.Subset K) : I.Subset K :=
  ⟨g.1.trans h.1, h.2.trans g.2⟩

theorem subset_iff (I J : RatInterval) : I.Subset J ↔ ∀ x, I.Mem x → J.Mem x := by
  refine ⟨fun h _ hx => mem_mono h hx, fun h => ?_⟩
  have h' : (I.lo : ℝ) ≤ I.hi := by exact_mod_cast I.le
  exact ⟨by exact_mod_cast (h _ ⟨le_rfl, h'⟩).1, by exact_mod_cast (h _ ⟨h', le_rfl⟩).2⟩

def point (q : ℚ) : RatInterval := ⟨q, q, le_rfl⟩
theorem mem_point (q : ℚ) : (point q).Mem q := ⟨le_rfl, le_rfl⟩

def add (I J : RatInterval) : RatInterval := ⟨I.lo + J.lo, I.hi + J.hi, add_le_add I.le J.le⟩
def neg (I : RatInterval) : RatInterval := ⟨-I.hi, -I.lo, neg_le_neg I.le⟩
def sub (I J : RatInterval) : RatInterval := I.add J.neg

theorem add_mono {I I' J J' : RatInterval} (h : I.Subset I') (g : J.Subset J') :
    (I.add J).Subset (I'.add J') := ⟨add_le_add h.1 g.1, add_le_add h.2 g.2⟩

theorem neg_mono {I J : RatInterval} (h : I.Subset J) : I.neg.Subset J.neg :=
  ⟨neg_le_neg h.2, neg_le_neg h.1⟩

variable {I J : RatInterval} {x y : ℝ}
theorem mem_add (hx : I.Mem x) (hy : J.Mem y) : (I.add J).Mem (x + y) := by
  simpa [Mem, add] using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)
theorem mem_neg (hx : I.Mem x) : I.neg.Mem (-x) := by
  simpa [Mem, neg] using And.intro (neg_le_neg hx.2) (neg_le_neg hx.1)
theorem mem_sub (hx : I.Mem x) (hy : J.Mem y) : (I.sub J).Mem (x - y) := by
  simpa [sub, sub_eq_add_neg] using mem_add hx (mem_neg hy)

private theorem affine_bounds {a b t s l u : ℝ} (ha : a ≤ t) (hb : t ≤ b)
    (h₁ : l ≤ a * s ∧ a * s ≤ u) (h₂ : l ≤ b * s ∧ b * s ≤ u) :
    l ≤ t * s ∧ t * s ≤ u := by
  rcases le_total 0 s with hs | hs
  · exact ⟨h₁.1.trans (mul_le_mul_of_nonneg_right ha hs),
      (mul_le_mul_of_nonneg_right hb hs).trans h₂.2⟩
  · exact ⟨h₂.1.trans (mul_le_mul_of_nonpos_right hb hs),
      (mul_le_mul_of_nonpos_right ha hs).trans h₁.2⟩

def mul (I J : RatInterval) : RatInterval :=
  ⟨min (min (I.lo*J.lo) (I.lo*J.hi)) (min (I.hi*J.lo) (I.hi*J.hi)),
   max (max (I.lo*J.lo) (I.lo*J.hi)) (max (I.hi*J.lo) (I.hi*J.hi)), by grind⟩

theorem mem_mul (hx : I.Mem x) (hy : J.Mem y) : (I.mul J).Mem (x*y) := by
  simp only [Mem, mul, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  apply affine_bounds hx.1 hx.2
  all_goals
    rw [mul_comm _ y]
    apply affine_bounds hy.1 hy.2 <;> first | (rw [mul_comm (J.lo : ℝ)]; grind) | (rw [mul_comm (J.hi : ℝ)]; grind)

def abs (I : RatInterval) : RatInterval :=
  ⟨max 0 (max I.lo (-I.hi)), max (-I.lo) I.hi, by have := I.le; grind⟩

theorem mem_abs (hx : I.Mem x) : I.abs.Mem |x| := by
  rcases hx with ⟨hl, hu⟩
  simp only [Mem, abs, Rat.cast_max, Rat.cast_neg, Rat.cast_zero, abs_eq_max_neg]
  grind

def sq (I : RatInterval) : RatInterval :=
  ⟨I.abs.lo^2, I.abs.hi^2, pow_le_pow_left₀ (le_max_left ..) I.abs.le 2⟩

theorem mem_sq (hx : I.Mem x) : I.sq.Mem (x^2) := by
  have h := mem_abs hx
  have h₀ : 0 ≤ (I.abs.lo : ℝ) := by exact_mod_cast (le_max_left .. : 0 ≤ I.abs.lo)
  simpa only [Mem, sq, Rat.cast_pow, sq_abs] using
    And.intro (pow_le_pow_left₀ h₀ h.1 2) (pow_le_pow_left₀ (abs_nonneg x) h.2 2)

def inv (I : RatInterval) (h : 0 < I.lo ∨ I.hi < 0) : RatInterval :=
  ⟨I.hi⁻¹, I.lo⁻¹, h.elim (fun hp => inv_anti₀ hp I.le)
    (fun hn => (inv_le_inv_of_neg hn (I.le.trans_lt hn)).2 I.le)⟩

theorem mem_inv (h : 0 < I.lo ∨ I.hi < 0) (hx : I.Mem x) : (I.inv h).Mem x⁻¹ := by
  simp only [Mem, inv, Rat.cast_inv]
  rcases h with hp | hn
  · have h₀ : 0 < (I.lo : ℝ) := by exact_mod_cast hp
    exact ⟨inv_anti₀ (h₀.trans_le hx.1) hx.2, inv_anti₀ h₀ hx.1⟩
  · have h₀ : (I.hi : ℝ) < 0 := by exact_mod_cast hn
    have h' := hx.2.trans_lt h₀
    exact ⟨(inv_le_inv_of_neg h₀ h').2 hx.2, (inv_le_inv_of_neg h' (hx.1.trans_lt h')).2 hx.1⟩

def div (I J : RatInterval) (h : 0 < J.lo ∨ J.hi < 0) := I.mul (J.inv h)
theorem mem_div (h : 0 < J.lo ∨ J.hi < 0) (hx : I.Mem x) (hy : J.Mem y) :
    (I.div J h).Mem (x/y) := by simpa [div, div_eq_mul_inv] using mem_mul hx (mem_inv h hy)

def sqrt (I : RatInterval) (_ : 0 ≤ I.lo) (a b : ℚ) (hb : 0 ≤ b)
    (ha₂ : a^2 ≤ I.lo) (hb₂ : I.hi ≤ b^2) : RatInterval :=
  ⟨a, b, by have := I.le; nlinarith⟩

theorem mem_sqrt (h : 0 ≤ I.lo) {a b : ℚ} (hb : 0 ≤ b) (ha₂ : a^2 ≤ I.lo)
    (hb₂ : I.hi ≤ b^2) (hx : I.Mem x) : (I.sqrt h a b hb ha₂ hb₂).Mem (Real.sqrt x) := by
  have h₀ : 0 ≤ (I.lo : ℝ) := by exact_mod_cast h
  have h₁ : (a : ℝ)^2 ≤ I.lo := by exact_mod_cast ha₂
  have h₂ : (I.hi : ℝ) ≤ (b : ℝ)^2 := by exact_mod_cast hb₂
  have h₃ : 0 ≤ (b : ℝ) := by exact_mod_cast hb
  exact ⟨by change (a : ℝ) ≤ _; nlinarith [Real.sq_sqrt (h₀.trans hx.1), Real.sqrt_nonneg x, hx.1],
    Real.sqrt_le_iff.mpr ⟨h₃, hx.2.trans h₂⟩⟩

def pow (I : RatInterval) (n : ℕ) : RatInterval :=
  if h : Even n then
    ⟨I.abs.lo^n, I.abs.hi^n, pow_le_pow_left₀ (le_max_left ..) I.abs.le n⟩
  else
    ⟨I.lo^n, I.hi^n, (Nat.not_even_iff_odd.mp h).pow_le_pow.mpr I.le⟩

theorem mem_pow (hx : I.Mem x) (n : ℕ) : (I.pow n).Mem (x^n) := by
  unfold pow
  split
  · rename_i he
    have ha := mem_abs hx
    have h₀ : 0 ≤ (I.abs.lo : ℝ) := by exact_mod_cast (le_max_left .. : 0 ≤ I.abs.lo)
    simpa only [Mem, Rat.cast_pow, he.pow_abs] using
      And.intro (pow_le_pow_left₀ h₀ ha.1 n) (pow_le_pow_left₀ (abs_nonneg _) ha.2 n)
  · rename_i he
    have ho := Nat.not_even_iff_odd.mp he
    simpa only [Mem, Rat.cast_pow] using And.intro (ho.pow_le_pow.mpr hx.1) (ho.pow_le_pow.mpr hx.2)

def sum {ι : Type*} (s : Finset ι) (f : ι → RatInterval) : RatInterval :=
  ⟨∑ i ∈ s, (f i).lo, ∑ i ∈ s, (f i).hi, Finset.sum_le_sum fun i _ => (f i).le⟩

theorem mem_sum {ι : Type*} {s : Finset ι} {f : ι → RatInterval} {g : ι → ℝ}
    (h : ∀ i ∈ s, (f i).Mem (g i)) : (sum s f).Mem (∑ i ∈ s, g i) := by
  simp only [Mem, sum, Rat.cast_sum]
  exact ⟨Finset.sum_le_sum fun i hi => (h i hi).1, Finset.sum_le_sum fun i hi => (h i hi).2⟩

def pi : RatInterval := ⟨3.14159265358979323846, 3.14159265358979323847, by norm_num⟩
theorem mem_pi : pi.Mem Real.pi := by
  constructor
  · convert Real.pi_gt_d20.le using 1; norm_num [pi]
  · convert Real.pi_lt_d20.le using 1; norm_num [pi]

def sqrtPi : RatInterval := pi.sqrt (by norm_num [pi]) 1.77245385090551602729 1.77245385090551602731
  (by norm_num) (by norm_num [pi]) (by norm_num [pi])
theorem mem_sqrtPi : sqrtPi.Mem (Real.sqrt Real.pi) := mem_sqrt _ _ _ _ mem_pi

end RatInterval

open Set Filter MeasureTheory
open scoped Topology BigOperators

private def expPoly {K : Type*} [Field K] (q : K) (n : ℕ) : K :=
  ∑ i ∈ Finset.range (n+1), (-q)^i / i.factorial

private theorem exp_remainder (q : ℝ) (n : ℕ) :
    ∃ z : ℝ, Real.exp (-q) - expPoly q n =
      (-q)^(n+1) * Real.exp (-q*z) / (n+1).factorial := by
  let f := fun t : ℝ => Real.exp (-q*t)
  have hf : ContDiff ℝ ⊤ f := by dsimp [f]; fun_prop
  have hn : (0 : ℝ) ≠ 1 := zero_ne_one
  obtain ⟨z, _, hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hn
    (hf.of_le (by simp)).contDiffOn
  have hp : taylorWithinEval f n (uIcc 0 1) 0 1 = expPoly q n := by
    rw [taylor_within_apply, expPoly]
    apply Finset.sum_congr rfl
    intro k _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hn)
      ((hf.of_le (by simp)).contDiffAt) left_mem_uIcc, iteratedDeriv_exp_const_mul]
    simp [div_eq_mul_inv, mul_comm]
  refine ⟨z, ?_⟩
  rw [hp, iteratedDeriv_exp_const_mul] at hz
  simpa [f] using hz

private theorem exp_bounds {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    expPoly q (2*n+1) ≤ Real.exp (-q) ∧ Real.exp (-q) ≤ expPoly q (2*n) := by
  obtain ⟨z, hz⟩ := exp_remainder q (2*n+1)
  obtain ⟨w, hw⟩ := exp_remainder q (2*n)
  rw [show 2*n+1+1 = 2*(n+1) by omega, pow_mul] at hz
  rw [pow_succ, pow_mul] at hw
  constructor
  · apply sub_nonneg.mp
    rw [hz]
    positivity
  · apply sub_nonpos.mp
    rw [hw]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
        (Real.exp_nonneg _)) (by positivity)

namespace RatInterval

private theorem exp_point_bounds {q : ℚ} (hq : 0 ≤ q) (n : ℕ) :
    ((expPoly q (2*n+1) : ℚ) : ℝ) ≤ Real.exp (-(q : ℝ)) ∧
      Real.exp (-(q : ℝ)) ≤ ((expPoly q (2*n) : ℚ) : ℝ) := by
  simpa [expPoly] using exp_bounds (q := (q : ℝ)) (by exact_mod_cast hq) n

private def expSmall (q : ℚ) (hq : 0 ≤ q) (n : ℕ) : RatInterval :=
  ⟨max 0 (expPoly q (2*n+1)), expPoly q (2*n), by
    have h := exp_point_bounds hq n
    exact_mod_cast (max_le (Real.exp_nonneg _ |>.trans h.2) (h.1.trans h.2))⟩

private theorem mem_expSmall {q : ℚ} (hq : 0 ≤ q) (n : ℕ) :
    (expSmall q hq n).Mem (Real.exp (-(q : ℝ))) := by
  have h := exp_point_bounds hq n
  simpa [expSmall, Mem] using And.intro (max_le (Real.exp_nonneg _) h.1) h.2

/-- Outward dyadic rounding bounds the size of intermediate numerators and denominators. -/
def roundOut (I : RatInterval) (bits : ℕ) : RatInterval :=
  let d : ℚ := 2^bits
  ⟨⌊I.lo*d⌋/d, ⌈I.hi*d⌉/d, by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (Int.floor_le _).trans ((mul_le_mul_of_nonneg_right I.le (by positivity)).trans
      (Int.le_ceil _))⟩

theorem subset_roundOut (I : RatInterval) (bits : ℕ) : I.Subset (I.roundOut bits) := by
  constructor
  · exact (div_le_iff₀ (by positivity)).2 (Int.floor_le _)
  · exact (le_div_iff₀ (by positivity)).2 (Int.le_ceil _)

private def squareTimes (bits : ℕ) : ℕ → RatInterval → RatInterval
  | 0, I => I.roundOut bits
  | k+1, I => ((squareTimes bits k I).sq).roundOut bits

private theorem mem_squareTimes (bits k : ℕ) {x : ℝ} {I : RatInterval} (hx : I.Mem x) :
    (squareTimes bits k I).Mem (x^(2^k)) := by
  induction k with
  | zero => simpa [squareTimes] using mem_mono (subset_roundOut I bits) hx
  | succ k ih =>
    rw [pow_succ 2 k, pow_mul]
    exact mem_mono (subset_roundOut _ bits) (mem_sq ih)

private def expPoint (q : ℚ) (hq : 0 ≤ q) (n bits : ℕ) : RatInterval :=
  let k := Nat.log2 (⌈q⌉₊) + 1
  squareTimes bits k (expSmall (q/2^k) (by positivity) n)

private theorem mem_expPoint {q : ℚ} (hq : 0 ≤ q) (n bits : ℕ) :
    (expPoint q hq n bits).Mem (Real.exp (-(q : ℝ))) := by
  let k := Nat.log2 (⌈q⌉₊) + 1
  have h := mem_squareTimes bits k (mem_expSmall (q := q/2^k) (by positivity) n)
  rw [← Real.exp_nat_mul] at h
  push_cast at h
  rw [mul_neg, show (2:ℝ)^k * ((q:ℝ) / 2^k) = q by field_simp] at h
  exact h

def expNeg (I : RatInterval) (h : 0 ≤ I.lo) (n : ℕ := 8) (bits : ℕ := 64) : RatInterval :=
  ⟨(expPoint I.hi (h.trans I.le) n bits).lo, (expPoint I.lo h n bits).hi, by
    have hm : Real.exp (-(I.hi : ℝ)) ≤ Real.exp (-(I.lo : ℝ)) :=
      Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast I.le))
    exact_mod_cast ((mem_expPoint (h.trans I.le) n bits).1.trans
      (hm.trans (mem_expPoint h n bits).2))⟩

theorem mem_expNeg {I : RatInterval} {x : ℝ} (h : 0 ≤ I.lo) (hx : I.Mem x)
    (n : ℕ := 8) (bits : ℕ := 64) : (I.expNeg h n bits).Mem (Real.exp (-x)) :=
  ⟨(mem_expPoint (h.trans I.le) n bits).1.trans (Real.exp_le_exp.mpr (neg_le_neg hx.2)),
    (Real.exp_le_exp.mpr (neg_le_neg hx.1)).trans (mem_expPoint h n bits).2⟩

end RatInterval

noncomputable def boysF0 (T : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, Real.exp (-T*t^2)

theorem boysF0_zero : boysF0 0 = 1 := by simp [boysF0]

theorem boysF0_antitone : Antitone boysF0 := by
  intro a b hab
  apply intervalIntegral.integral_mono zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) ..)
    (Continuous.intervalIntegrable (by fun_prop) ..)
  intro t
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hab) (sq_nonneg t))

def boysTaylor {K : Type*} [Field K] (q : K) (n : ℕ) : K :=
  ∑ i ∈ Finset.range (n+1), (-q)^i / ((i.factorial : K)*(2*i+1))

private theorem integral_expPoly (q : ℝ) (n : ℕ) :
    (∫ t in (0 : ℝ)..1, expPoly (q*t^2) n) = boysTaylor q n := by
  let a (i : ℕ) := (-q)^i / (i.factorial : ℝ)
  have he (t : ℝ) : expPoly (q*t^2) n =
      ∑ i ∈ Finset.range (n+1), a i * t^(2*i) := by
    apply Finset.sum_congr rfl
    intro i _
    simp [a, ← neg_mul, mul_pow, pow_mul, div_eq_mul_inv, mul_right_comm]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum (fun i _ => Continuous.intervalIntegrable
    (show Continuous (fun t : ℝ => a i * t^(2*i)) by fun_prop) ..)]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_const_mul, integral_pow]
  simp [a, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

theorem boysF0_taylor_bounds {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    boysTaylor q (2*n+1) ≤ boysF0 q ∧ boysF0 q ≤ boysTaylor q (2*n) := by
  have hc (l : ℕ) : Continuous (fun t : ℝ => expPoly (q*t^2) l) := by unfold expPoly; fun_prop
  have hg : Continuous (fun t : ℝ => Real.exp (-q*t^2)) := by fun_prop
  simp only [← integral_expPoly, boysF0]
  constructor
  · apply intervalIntegral.integral_mono zero_le_one ((hc _).intervalIntegrable ..) (hg.intervalIntegrable ..)
    exact fun t => by simpa using (exp_bounds (mul_nonneg hq (sq_nonneg t)) n).1
  · apply intervalIntegral.integral_mono zero_le_one (hg.intervalIntegrable ..) ((hc _).intervalIntegrable ..)
    exact fun t => by simpa using (exp_bounds (mul_nonneg hq (sq_nonneg t)) n).2

theorem boysF0_gaussian_bounds {T : ℝ} (hT : 0 < T) :
    Real.sqrt (Real.pi/T)/2 - Real.exp (-T)/(2*T) ≤ boysF0 T ∧
      boysF0 T ≤ Real.sqrt (Real.pi/T)/2 := by
  let g := fun t : ℝ => Real.exp (-T*t^2)
  have hg : Integrable g := integrable_exp_neg_mul_sq hT
  have hw : Integrable (fun t : ℝ => t*g t) := integrable_mul_exp_neg_mul_sq hT
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => -(2*T)⁻¹*g t) (x*g x) x := by
    dsimp [g]
    convert! (((hasDerivAt_pow 2 x).const_mul (-T)).exp.const_mul (-(2*T)⁻¹)) using 1
    field_simp
    ring
  have lim : Tendsto (fun t : ℝ => -(2*T)⁻¹*g t) atTop (𝓝 (-(2*T)⁻¹*0)) :=
    Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr hT)))
  have hw' := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (1 : ℝ)) (fun x _ => hd x)
    hw.integrableOn lim
  have htail : (∫ t in Ioi 1, g t) ≤ Real.exp (-T)/(2*T) := by
    calc
      _ ≤ ∫ t in Ioi 1, t*g t := setIntegral_mono_on hg.integrableOn hw.integrableOn
        measurableSet_Ioi fun t ht => le_mul_of_one_le_left (Real.exp_nonneg _) ht.le
      _ = _ := by rw [hw']; simp [g, div_eq_mul_inv, mul_comm]
  have ht₀ : 0 ≤ ∫ t in Ioi 1, g t := integral_nonneg fun _ => Real.exp_nonneg _
  have hsum : boysF0 T + (∫ t in Ioi 1, g t) = Real.sqrt (Real.pi/T)/2 :=
    (intervalIntegral.integral_interval_add_Ioi hg.integrableOn hg.integrableOn).trans
      (integral_gaussian_Ioi T)
  constructor <;> linarith


namespace RatInterval

private def sqrtDigit (q d : ℚ) := Nat.sqrt ⌊q*d^2⌋₊

private theorem sqrtDigit_bounds {q d : ℚ} (hq : 0 ≤ q) (hd : 0 < d) :
    ((sqrtDigit q d : ℚ)/d)^2 ≤ q ∧ q ≤ ((sqrtDigit q d + 1 : ℚ)/d)^2 := by
  let n := ⌊q*d^2⌋₊
  have hl : (n.sqrt : ℚ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  have hu : (n : ℚ)+1 ≤ ((n.sqrt : ℚ)+1)^2 := by exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_succ_sqrt' n))
  have ha : (n : ℚ) ≤ q*d^2 := Nat.floor_le (by positivity)
  have hb : q*d^2 < (n : ℚ)+1 := Nat.lt_floor_add_one _
  exact ⟨by rw [div_pow, div_le_iff₀ (by positivity)]; exact hl.trans ha,
    by rw [div_pow, le_div_iff₀ (by positivity)]; exact hb.le.trans hu⟩

def sqrtGrid (I : RatInterval) (h : 0 ≤ I.lo) (bits : ℕ := 64) : RatInterval :=
  let d : ℚ := 2^bits
  I.sqrt h (sqrtDigit I.lo d/d) ((sqrtDigit I.hi d+1)/d) (by positivity)
    (sqrtDigit_bounds h (by positivity)).1 (sqrtDigit_bounds (h.trans I.le) (by positivity)).2

theorem mem_sqrtGrid {I : RatInterval} {x : ℝ} (h : 0 ≤ I.lo) (hx : I.Mem x)
    (bits : ℕ := 64) : (I.sqrtGrid h bits).Mem (Real.sqrt x) :=
  mem_sqrt h (by positivity) (sqrtDigit_bounds h (by positivity)).1
    (sqrtDigit_bounds (h.trans I.le) (by positivity)).2 hx

end RatInterval

private theorem boys_rat_bounds {q : ℚ} (hq : 0 ≤ q) (n : ℕ) :
    ((boysTaylor q (2*n+1) : ℚ) : ℝ) ≤ boysF0 q ∧ boysF0 q ≤ ((boysTaylor q (2*n) : ℚ) : ℝ) := by
  simpa [boysTaylor] using boysF0_taylor_bounds (q := (q : ℝ)) (by exact_mod_cast hq) n

private def gaussianMass (q : ℚ) (hq : 0 < q) (bits : ℕ) : RatInterval :=
  let arg : RatInterval := ⟨RatInterval.pi.lo/q, RatInterval.pi.hi/q,
    div_le_div_of_nonneg_right RatInterval.pi.le hq.le⟩
  (arg.sqrtGrid (div_nonneg (by norm_num [RatInterval.pi]) hq.le) bits).mul (.point (1/2))

private theorem mem_gaussianMass {q : ℚ} (hq : 0 < q) (bits : ℕ) :
    (gaussianMass q hq bits).Mem (Real.sqrt (Real.pi/(q : ℝ))/2) := by
  let arg : RatInterval := ⟨RatInterval.pi.lo/q, RatInterval.pi.hi/q,
    div_le_div_of_nonneg_right RatInterval.pi.le hq.le⟩
  have hp : 0 ≤ (q : ℝ) := by exact_mod_cast hq.le
  have hx : arg.Mem (Real.pi/(q : ℝ)) := by
    simpa only [RatInterval.Mem, arg, Rat.cast_div] using
      And.intro (div_le_div_of_nonneg_right RatInterval.mem_pi.1 hp)
        (div_le_div_of_nonneg_right RatInterval.mem_pi.2 hp)
  have hy := RatInterval.mem_sqrtGrid (I := arg) (div_nonneg (by norm_num [RatInterval.pi]) hq.le) hx bits
  simpa [gaussianMass, arg, div_eq_mul_inv] using RatInterval.mem_mul hy (RatInterval.mem_point (1/2))

private def gaussTailUpper (q : ℚ) (hq : 0 < q) (bits : ℕ) : ℚ :=
  ((RatInterval.point q).expNeg hq.le 8 bits).hi/(2*q)

private theorem le_gaussTailUpper {q : ℚ} (hq : 0 < q) (bits : ℕ) :
    Real.exp (-(q : ℝ))/(2*q) ≤ (gaussTailUpper q hq bits : ℝ) := by
  have h := (RatInterval.mem_expNeg (I := .point q) hq.le (RatInterval.mem_point q) 8 bits).2
  simpa [gaussTailUpper] using div_le_div_of_nonneg_right h (by exact_mod_cast (by positivity : 0 ≤ 2*q))

private def boysPoint (q : ℚ) (hq : 0 ≤ q) (n bits : ℕ) : RatInterval :=
  if h : q ≤ 30 then
    ⟨boysTaylor q (2*n+1), boysTaylor q (2*n), by
      exact_mod_cast (boys_rat_bounds hq n).1.trans (boys_rat_bounds hq n).2⟩
  else
    let hp : 0 < q := by linarith
    let a := gaussianMass q hp bits
    ⟨a.lo - gaussTailUpper q hp bits, a.hi, by
      have hr := (Real.exp_nonneg (-(q : ℝ)))
      have htail := le_gaussTailUpper hp bits
      have : 0 ≤ gaussTailUpper q hp bits := by
        exact_mod_cast (div_nonneg hr (by exact_mod_cast (by positivity : 0 ≤ 2*q))).trans htail
      linarith [a.le]⟩

private theorem mem_boysPoint {q : ℚ} (hq : 0 ≤ q) (n bits : ℕ) :
    (boysPoint q hq n bits).Mem (boysF0 q) := by
  unfold boysPoint
  split
  · exact boys_rat_bounds hq n
  · rename_i hn
    have hp : 0 < q := by linarith
    have h := boysF0_gaussian_bounds (by exact_mod_cast hp : 0 < (q : ℝ))
    have hm := mem_gaussianMass hp bits
    exact ⟨by simpa only [Rat.cast_sub] using
      (sub_le_sub hm.1 (le_gaussTailUpper hp bits)).trans h.1, h.2.trans hm.2⟩

def boysF0Interval (I : RatInterval) (h : 0 ≤ I.lo) (n : ℕ := 64) (bits : ℕ := 64) : RatInterval :=
  ⟨(boysPoint I.hi (h.trans I.le) n bits).lo, (boysPoint I.lo h n bits).hi, by
    exact_mod_cast (mem_boysPoint (h.trans I.le) n bits).1.trans
      ((boysF0_antitone (by exact_mod_cast I.le)).trans (mem_boysPoint h n bits).2)⟩

theorem mem_boysF0Interval {I : RatInterval} {T : ℝ} (h : 0 ≤ I.lo) (hT : I.Mem T)
    (n : ℕ := 64) (bits : ℕ := 64) : (boysF0Interval I h n bits).Mem (boysF0 T) :=
  ⟨(mem_boysPoint (h.trans I.le) n bits).1.trans (boysF0_antitone hT.2),
    (boysF0_antitone hT.1).trans (mem_boysPoint h n bits).2⟩


open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)
noncomputable abbrev matCLM {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : E n →L[ℝ] E m :=
  M.toEuclideanLin.toContinuousLinearMap

variable {m n : ℕ}

private theorem dot_self (v : E m) : (v : Fin m → ℝ) ⬝ᵥ v = ‖v‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

private theorem ldl_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (L : Matrix ι κ ℝ) {D : κ → ℝ} (hD : ∀ i, 0 ≤ D i) (v : ι → ℝ) :
    0 ≤ v ⬝ᵥ ((L * diagonal D * Lᵀ) *ᵥ v) := by
  simpa using ((PosSemidef.diagonal hD).mul_mul_conjTranspose_same L).dotProduct_mulVec_nonneg v

private theorem model_form_bound {G L : Matrix (Fin m) (Fin m) ℝ} {D : Fin m → ℝ} {μ : ℝ}
    (hD : ∀ i, 0 ≤ D i) (cert : μ^2 • (1 : Matrix _ _ ℝ) - G = L * diagonal D * Lᵀ)
    (v : E m) : (v : Fin m → ℝ) ⬝ᵥ (G *ᵥ v) ≤ μ^2 * ‖v‖^2 := by
  have h := ldl_nonneg L hD (v : Fin m → ℝ)
  rw [← cert, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    dot_self, smul_eq_mul] at h
  linarith

private theorem gram_to_op (M : Matrix (Fin m) (Fin n) ℝ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ v : E m, (v : Fin m → ℝ) ⬝ᵥ ((M*Mᵀ) *ᵥ v) ≤ b^2 * ‖v‖^2) :
    ‖matCLM M‖ ≤ b := by
  have ht : ‖matCLM Mᵀ‖ = ‖matCLM M‖ := by
    change ‖Mᵀ‖ = ‖M‖
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M
  rw [← ht]
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro v
  have hv := h v
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose] at hv
  change (matCLM Mᵀ v : Fin n → ℝ) ⬝ᵥ (matCLM Mᵀ v) ≤ _ at hv
  rw [dot_self, ← mul_pow] at hv
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hv

theorem opNorm_le_of_ldl {M : Matrix (Fin m) (Fin n) ℝ} {μ : ℝ} (hμ : 0 ≤ μ)
    {L : Matrix (Fin m) (Fin m) ℝ} {D : Fin m → ℝ} (hD : ∀ i, 0 ≤ D i)
    (cert : μ^2 • (1 : Matrix _ _ ℝ) - M*Mᵀ = L*diagonal D*Lᵀ) : ‖matCLM M‖ ≤ μ :=
  gram_to_op M hμ (model_form_bound hD cert)

theorem opNorm_le_of_sum_sq (M : Matrix (Fin m) (Fin n) ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∑ i, ∑ j, M i j ^ 2 ≤ ε^2) : ‖matCLM M‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro v
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ i, (∑ j, M i j ^ 2) * ∑ j, (v j)^2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ (M i) (v : Fin n → ℝ)
    _ = _ := Finset.sum_mul .. |>.symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

theorem opNorm_le_of_perturbation (M M₀ : Matrix (Fin m) (Fin n) ℝ) {μ ε : ℝ}
    (h₀ : ‖matCLM M₀‖ ≤ μ) (hε : 0 ≤ ε) (h : ∑ i, ∑ j, (M i j-M₀ i j)^2 ≤ ε^2) :
    ‖matCLM M‖ ≤ μ+ε := by
  have h' := opNorm_le_of_sum_sq (M-M₀) hε h
  change ‖M-M₀‖ ≤ ε at h'
  change ‖M‖ ≤ μ+ε
  calc
    ‖M‖ = ‖M-M₀+M₀‖ := by rw [sub_add_cancel]
    _ ≤ ‖M-M₀‖+‖M₀‖ := norm_add_le ..
    _ ≤ ε+μ := add_le_add h' h₀
    _ = _ := add_comm ..

theorem opNorm_le_of_gram_perturbation (M : Matrix (Fin m) (Fin n) ℝ)
    (G₀ L : Matrix (Fin m) (Fin m) ℝ) {μ ε : ℝ} (_hμ : 0 ≤ μ) (hε : 0 ≤ ε)
    {D : Fin m → ℝ} (hD : ∀ i, 0 ≤ D i)
    (cert : μ^2 • (1 : Matrix _ _ ℝ) - G₀ = L*diagonal D*Lᵀ)
    (h : ∑ i, ∑ j, ((M*Mᵀ) i j - G₀ i j)^2 ≤ ε^2) :
    ‖matCLM M‖ ≤ Real.sqrt (μ^2+ε) := by
  let Δ := M*Mᵀ-G₀
  have hΔ := opNorm_le_of_sum_sq Δ hε h
  apply gram_to_op M (Real.sqrt_nonneg _)
  intro v
  have ha := model_form_bound hD cert v
  have he : (v : Fin m → ℝ) ⬝ᵥ (Δ *ᵥ v) ≤ ε * ‖v‖^2 := by
    rw [← Matrix.inner_toEuclideanCLM Δ v v]
    calc
      _ ≤ ‖v‖ * ‖matCLM Δ v‖ := real_inner_le_norm ..
      _ ≤ ‖v‖ * (ε * ‖v‖) := by
        gcongr
        exact ((matCLM Δ).le_opNorm v).trans (mul_le_mul_of_nonneg_right hΔ (norm_nonneg _))
      _ = _ := by ring
  rw [show M*Mᵀ = G₀+Δ by dsimp [Δ]; abel, add_mulVec, dotProduct_add,
    Real.sq_sqrt (by positivity)]
  linarith

open scoped Matrix.Norms.Frobenius in
/-- Explicit notation allows the Frobenius and spectral norms in the same statement. -/
noncomputable def frobeniusNorm (A : Matrix (Fin m) (Fin n) ℝ) : ℝ := ‖A‖

theorem frobeniusNorm_eq (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusNorm A = Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
  rw [frobeniusNorm, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp

theorem opNorm_le_of_gram_frobenius (M : Matrix (Fin m) (Fin n) ℝ)
    (G₀ L : Matrix (Fin m) (Fin m) ℝ) {μ ε : ℝ} (hμ : 0 ≤ μ) (hε : 0 ≤ ε)
    {D : Fin m → ℝ} (hD : ∀ i, 0 ≤ D i)
    (cert : μ^2 • (1 : Matrix _ _ ℝ) - G₀ = L*diagonal D*Lᵀ)
    (h : frobeniusNorm (M*Mᵀ-G₀) ≤ ε) : ‖matCLM M‖ ≤ Real.sqrt (μ^2+ε) := by
  apply opNorm_le_of_gram_perturbation M G₀ L hμ hε hD cert
  exact (Real.sqrt_le_iff.mp ((frobeniusNorm_eq _).symm.trans_le h)).2

theorem symmetric_lower_bound {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Q : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (c : ℝ) {L : Matrix κ κ ℝ} {D : κ → ℝ}
    (hD : ∀ i, 0 ≤ D i)
    (cert : Bᵀ*Q*B + c • (Bᵀ*B) = L*diagonal D*Lᵀ) (u : κ → ℝ) :
    -c * ((B *ᵥ u) ⬝ᵥ (B *ᵥ u)) ≤ (B *ᵥ u) ⬝ᵥ (Q *ᵥ (B *ᵥ u)) := by
  have h := ldl_nonneg L hD u
  rw [← cert, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec,
    dotProduct_transpose_mulVec, dotProduct_comm (Q *ᵥ _)] at h
  linarith


theorem approximate_inverse (A P : Matrix (Fin m) (Fin m) ℝ) {δ : ℝ}
    (h : ‖matCLM (1-P*A)‖ ≤ δ) (hδ : δ < 1) :
    ∃ e : E m ≃L[ℝ] E m, e.toContinuousLinearMap = matCLM A ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ ‖matCLM P‖/(1-δ) ∧
      ‖e.symm.toContinuousLinearMap-matCLM P‖ ≤ δ*‖matCLM P‖/(1-δ) := by
  let R := matCLM (1-P*A)
  have hd := (norm_nonneg R).trans h
  have hpos : 0 < 1-δ := sub_pos.mpr hδ
  have hr (x : E m) : R x = x-matCLM P (matCLM A x) := by
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (1-P*A) x = _
    simp [map_sub, map_mul]
    rfl
  have hres (x : E m) : ‖x-matCLM P (matCLM A x)‖ ≤ δ*‖x‖ :=
    (hr x) ▸ ((R.le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
  have hlow (x : E m) : (1-δ)*‖x‖ ≤ ‖matCLM P‖*‖matCLM A x‖ := by
    have hh : ‖x‖ ≤ ‖x-matCLM P (matCLM A x)‖ + ‖matCLM P (matCLM A x)‖ := by
      simpa using norm_add_le (x-matCLM P (matCLM A x)) (matCLM P (matCLM A x))
    linarith [hres x, (matCLM P).le_opNorm (matCLM A x)]
  have hinj : Function.Injective A.toEuclideanLin := by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    change matCLM A x = 0 at hx
    have hx' := hlow x
    rw [hx, norm_zero, mul_zero] at hx'
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hx' hpos) (norm_nonneg _))
  let e := (LinearEquiv.ofInjectiveEndo A.toEuclideanLin hinj).toContinuousLinearEquiv
  have he (x : E m) : matCLM A (e.symm x) = x := e.apply_symm_apply x
  have bound (x : E m) : ‖e.symm x‖ ≤ (‖matCLM P‖/(1-δ))*‖x‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm ‖e.symm x‖]
    simpa only [he] using hlow (e.symm x)
  refine ⟨e, rfl, ContinuousLinearMap.opNorm_le_bound _ (by positivity) bound,
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_)⟩
  have hx := hres (e.symm x)
  rw [he] at hx
  exact hx.trans ((mul_le_mul_of_nonneg_left (bound x) hd).trans_eq (by ring))

/-- The ordered input coordinates use Mathlib's little-endian finite-function equivalence. -/
noncomputable def pureTensor {k : ℕ} : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => E m) (E (m^k)) :=
  (WithLp.linearEquiv 2 ℝ (Fin (m^k) → ℝ)).symm.toLinearMap.compMultilinearMap
    (MultilinearMap.pi fun j => (MultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compLinearMap
      (fun i => EuclideanSpace.projₗ (finFunctionFinEquiv.symm j i)))

theorem pureTensor_apply {k : ℕ} (x : Fin k → E m) (j : Fin (m^k)) :
    pureTensor x j = ∏ i, x i (finFunctionFinEquiv.symm j i) := rfl

theorem norm_pureTensor {k : ℕ} (x : Fin k → E m) : ‖pureTensor x‖ = ∏ i, ‖x i‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.prod_pow]
  simp_rw [pureTensor_apply, ← Finset.prod_pow, EuclideanSpace.real_norm_sq_eq, Fintype.prod_sum]
  exact finFunctionFinEquiv.symm.sum_comp (fun p : Fin k → Fin m => ∏ i, (x i (p i))^2)

noncomputable def tensorMap {k : ℕ} (M : Matrix (Fin m) (Fin (m^k)) ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => E m) (E m) :=
  (matCLM M).compContinuousMultilinearMap (pureTensor.mkContinuous 1
    (fun x => by rw [one_mul, norm_pureTensor]))

theorem tensorMap_apply {k : ℕ} (M : Matrix (Fin m) (Fin (m^k)) ℝ) (x : Fin k → E m) (i : Fin m) :
    tensorMap M x i = ∑ j, M i j * ∏ a, x a (finFunctionFinEquiv.symm j a) := rfl

theorem norm_tensorMap_le {k : ℕ} (M : Matrix (Fin m) (Fin (m^k)) ℝ) :
    ‖tensorMap M‖ ≤ ‖matCLM M‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro x
  change ‖matCLM M (pureTensor x)‖ ≤ _
  rw [← norm_pureTensor]
  exact (matCLM M).le_opNorm _

theorem norm_le_of_flattening {k : ℕ}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin k => E m) (E m))
    (M : Matrix (Fin m) (Fin (m^k)) ℝ)
    (h : ∀ (x : Fin k → E m) (i : Fin m), B x i = ∑ j, M i j * ∏ a, x a (finFunctionFinEquiv.symm j a)) :
    ‖B‖ ≤ ‖matCLM M‖ := by
  have he : B = tensorMap M := by
    apply ContinuousMultilinearMap.ext
    intro x
    ext i
    exact h x i
  exact he ▸ norm_tensorMap_le M

theorem norm_tensorMap_le_frobenius {k : ℕ} (M : Matrix (Fin m) (Fin (m^k)) ℝ) :
    ‖tensorMap M‖ ≤ Real.sqrt (∑ i, ∑ j, M i j ^ 2) :=
  (norm_tensorMap_le M).trans (opNorm_le_of_sum_sq M (Real.sqrt_nonneg _)
    (by rw [Real.sq_sqrt (by positivity)]))

def symmetricPairBasis (m : ℕ) : Matrix (Fin m × Fin m) (Sym2 (Fin m)) ℤ :=
  fun ij p => if s(ij.1, ij.2) = p then 1 else 0

def symmetricPairWeight (p : Sym2 (Fin m)) : ℤ := if p.IsDiag then 1 else 2

theorem symmetricPair_card (m : ℕ) : Fintype.card (Sym2 (Fin m)) = m*(m+1)/2 := by
  simp [Sym2.card, Nat.choose_two_right, Nat.mul_comm]

theorem symmetricPair_gram (m : ℕ) : (symmetricPairBasis m)ᵀ * symmetricPairBasis m =
    Matrix.diagonal symmetricPairWeight := by
  ext p q
  by_cases hp : p = q
  · subst q
    induction p using Sym2.inductionOn with
    | hf a b =>
      let F : Finset (Fin m × Fin m) := {(a,b), (b,a)}
      have h (ij : Fin m × Fin m) : s(ij.1, ij.2) = s(a,b) ↔ ij ∈ F := by
        simpa only [F, Finset.mem_insert, Finset.mem_singleton, Prod.swap_prod_mk] using
          (Sym2.mk_eq_mk_iff (p := ij) (q := (a,b)))
      have hs (P : Prop) [Decidable P] : (if P then (1:ℤ) else 0)*(if P then 1 else 0) =
          (if P then 1 else 0) := by split <;> simp
      simp only [Matrix.mul_apply, Matrix.transpose_apply, symmetricPairBasis, h,
        Matrix.diagonal_apply_eq, symmetricPairWeight, Sym2.mk_isDiag_iff, hs]
      have hf : Finset.univ.filter (· ∈ F) = F := by ext; simp
      rw [Finset.sum_boole, hf]
      by_cases hab : a = b <;> simp [F, hab]
  · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_ne _ hp]
    apply Finset.sum_eq_zero
    intro ij _
    unfold symmetricPairBasis
    split <;> simp_all

noncomputable def symmetricSquareCoords (x : Fin m → ℝ) : Sym2 (Fin m) → ℝ :=
  Sym2.lift ⟨fun i j => x i*x j, fun _ _ => mul_comm ..⟩

theorem symmetricPair_mulVec (x : Fin m → ℝ) :
    (symmetricPairBasis m).map (Int.cast : ℤ → ℝ) *ᵥ symmetricSquareCoords x =
      fun ij => x ij.1 * x ij.2 := by
  ext ij
  simp [mulVec, dotProduct, symmetricPairBasis, symmetricSquareCoords, ite_mul]


/-- Caller-supplied numbering lets certificate generators retain their row and column order. -/
def finSymmetricPairBasis (rows : Fin (m^2) ≃ Fin m × Fin m)
    (cols : Fin (m*(m+1)/2) ≃ Sym2 (Fin m)) := (symmetricPairBasis m).submatrix rows cols

theorem finSymmetricPair_gram (rows : Fin (m^2) ≃ Fin m × Fin m)
    (cols : Fin (m*(m+1)/2) ≃ Sym2 (Fin m)) :
    (finSymmetricPairBasis rows cols)ᵀ * finSymmetricPairBasis rows cols =
      diagonal (symmetricPairWeight ∘ cols) := by
  change (symmetricPairBasis m)ᵀ.submatrix cols rows * (symmetricPairBasis m).submatrix rows cols = _
  rw [Matrix.submatrix_mul_equiv, symmetricPair_gram, Matrix.submatrix_diagonal_equiv]

theorem finSymmetricPair_mulVec (rows : Fin (m^2) ≃ Fin m × Fin m)
    (cols : Fin (m*(m+1)/2) ≃ Sym2 (Fin m)) (x : Fin m → ℝ) :
    (finSymmetricPairBasis rows cols).map (Int.cast : ℤ → ℝ) *ᵥ (symmetricSquareCoords x ∘ cols) =
      fun j => x (rows j).1*x (rows j).2 := by
  change ((symmetricPairBasis m).map (Int.cast : ℤ → ℝ)).submatrix rows cols *ᵥ _ = _
  rw [Matrix.submatrix_mulVec_equiv]
  rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id, symmetricPair_mulVec]
  rfl

namespace PackedInt

/-- Signed radix polynomial of a row, with its first column in the units place. -/
def packRow {n : ℕ} (r : ℤ) (v : Fin n → ℤ) : ℤ := Fin.foldr n (fun j s => v j+r*s) 0

private theorem pack_succ {n : ℕ} (r : ℤ) (v : Fin (n+1) → ℤ) :
    packRow r v = v 0 + r*packRow r (fun j => v j.succ) := Fin.foldr_succ ..

theorem packRow_eq_sum {n : ℕ} (r : ℤ) (v : Fin n → ℤ) :
    packRow r v = ∑ j, v j*r^j.val := by
  induction n with
  | zero => simp [packRow]
  | succ n ih =>
    rw [pack_succ, ih, Fin.sum_univ_succ, Finset.mul_sum]
    simp [pow_succ, mul_comm, mul_left_comm]

theorem packRow_injective_of_bound {n : ℕ} {r : ℤ} (hr : 0 < r) {u v : Fin n → ℤ}
    (hcap : ∀ j, |u j-v j| < r) (h : packRow r u = packRow r v) : u = v := by
  induction n with
  | zero => exact Subsingleton.elim ..
  | succ n ih =>
    rw [pack_succ, pack_succ] at h
    have hd : r ∣ u 0 - v 0 := ⟨_, show u 0-v 0 = r*(
      packRow r (fun j : Fin n => v j.succ)-packRow r (fun j : Fin n => u j.succ)) by linarith⟩
    have h₀ := sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd (hcap 0))
    rw [h₀, add_right_inj, mul_right_inj' hr.ne'] at h
    have ht := ih (fun j => hcap j.succ) h
    exact funext (Fin.cases h₀ (fun j => congrFun ht j))

private def sumInt {n : ℕ} (f : Fin n → ℤ) := Fin.foldr n (fun j s => f j+s) 0

private theorem sumInt_eq {n : ℕ} (f : Fin n → ℤ) : sumInt f = ∑ j, f j := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih =>
    rw [Fin.sum_univ_succ, ← ih]
    exact Fin.foldr_succ ..

private def mass {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : ℤ :=
  sumInt fun i => sumInt fun j => |A i j|

private theorem mass_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    mass A = ∑ i, ∑ j, |A i j| := by simp [mass, sumInt_eq]

private theorem le_mass {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (i j) :
    |A i j| ≤ mass A := by
  rw [mass_eq]
  exact (Finset.single_le_sum (f := fun j => |A i j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum
      (f := fun i => ∑ j, |A i j|) (by intros; positivity) (Finset.mem_univ i))

private def radix {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin m) (Fin k) ℤ)
    (C : Matrix (Fin k) (Fin n) ℤ) : ℤ := 1 + mass A + mass B * mass C

private theorem product_cap {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (B : Matrix (Fin m) (Fin k) ℤ) (C : Matrix (Fin k) (Fin n) ℤ) (i j) :
    |A i j - (B*C) i j| < radix A B C := by
  have hC : 0 ≤ mass C := by rw [mass_eq]; positivity
  have hp : |(B*C) i j| ≤ mass B * mass C := by
    calc
      _ ≤ ∑ l, |B i l*C l j| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ l, |B i l| * mass C := Finset.sum_le_sum fun l _ => by rw [abs_mul]; gcongr; exact le_mass ..
      _ = (∑ l, |B i l|)*mass C := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        rw [mass_eq]; exact Finset.single_le_sum (f := fun a => ∑ l, |B a l|)
          (by intros; positivity) (Finset.mem_univ i)) hC
  unfold radix
  linarith [abs_sub (A i j) ((B*C) i j), le_mass A i j]

/-- Each row comparison uses one integer dot product against the packed right-hand rows. -/
def checkMul {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin m) (Fin k) ℤ)
    (C : Matrix (Fin k) (Fin n) ℤ) : Bool :=
  let r := radix A B C
  decide (∀ i, packRow r (A i) = sumInt (fun l => B i l * packRow r (C l)))

private theorem pack_product {m n k : ℕ} (B : Matrix (Fin m) (Fin k) ℤ)
    (C : Matrix (Fin k) (Fin n) ℤ) (i : Fin m) (r : ℤ) :
    packRow r ((B*C) i) = sumInt (fun l => B i l * packRow r (C l)) := by
  simp only [packRow_eq_sum, sumInt_eq, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem checkMul_iff {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin m) (Fin k) ℤ)
    (C : Matrix (Fin k) (Fin n) ℤ) : checkMul A B C = true ↔ A = B*C := by
  simp only [checkMul, decide_eq_true_eq, ← pack_product]
  constructor
  · intro h
    ext i j
    have hc := product_cap A B C i
    exact congrFun (packRow_injective_of_bound ((abs_nonneg _).trans_lt (hc j)) hc (h i)) j
  · rintro rfl i
    rfl

def checkLDL {m k : ℕ} (S : Matrix (Fin m) (Fin m) ℤ) (L : Matrix (Fin m) (Fin k) ℤ)
    (D : Fin k → ℤ) := checkMul S (fun i j => L i j*D j) Lᵀ

theorem checkLDL_iff {m k : ℕ} (S : Matrix (Fin m) (Fin m) ℤ) (L : Matrix (Fin m) (Fin k) ℤ)
    (D : Fin k → ℤ) : checkLDL S L D = true ↔ S = L*diagonal D*Lᵀ := by
  have hw : L*diagonal D = (fun i j => L i j*D j) := Matrix.ext fun i j => Matrix.mul_diagonal D L i j
  rw [hw]
  exact checkMul_iff S (fun i j => L i j*D j) Lᵀ

def realMatrix {ι κ : Type*} (A : Matrix ι κ ℤ) : Matrix ι κ ℝ := A.map (Int.cast : ℤ → ℝ)

theorem realMatrix_mul {ι κ υ : Type*} [Fintype κ] (B : Matrix ι κ ℤ) (C : Matrix κ υ ℤ) :
    realMatrix (B*C) = realMatrix B * realMatrix C := by
  ext i j
  simp [realMatrix, Matrix.mul_apply]

theorem real_mul_of_check {m n k : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {B : Matrix (Fin m) (Fin k) ℤ} {C : Matrix (Fin k) (Fin n) ℤ} (h : checkMul A B C = true) :
    realMatrix A = realMatrix B * realMatrix C := by rw [(checkMul_iff ..).mp h, realMatrix_mul]

theorem real_ldl_of_check {m k : ℕ} {S : Matrix (Fin m) (Fin m) ℤ} {L : Matrix (Fin m) (Fin k) ℤ}
    {D : Fin k → ℤ} (h : checkLDL S L D = true) :
    realMatrix S = realMatrix L * diagonal (fun j => (D j : ℝ)) * (realMatrix L)ᵀ := by
  rw [(checkLDL_iff ..).mp h, realMatrix_mul, realMatrix_mul]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [realMatrix, hij]

theorem scaled_real_ldl_of_check {m k : ℕ} {S : Matrix (Fin m) (Fin m) ℤ}
    {L : Matrix (Fin m) (Fin k) ℤ} {D : Fin k → ℤ} (h : checkLDL S L D = true)
    (a b : ℝ) : (a^2*b) • realMatrix S = (a • realMatrix L) *
      diagonal (fun j => b*(D j : ℝ)) * (a • realMatrix L)ᵀ := by
  rw [real_ldl_of_check h, show diagonal (fun j => b*(D j : ℝ)) =
    b • diagonal (fun j => (D j : ℝ)) by rw [← Matrix.diagonal_smul]; rfl]
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  ring_nf

end PackedInt

end W4_CoupledCluster.CCIntervalNorm
