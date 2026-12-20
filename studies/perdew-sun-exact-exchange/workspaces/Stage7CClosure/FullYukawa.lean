import Stage7CClosure.FullKernel
import Stage7CClosure.RefinedGaussian

noncomputable section
namespace Stage7C.Full
open PerdewSunSchurPSD PerdewSunSchurPSD6
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192

set_option exponentiation.threshold 1024
abbrev YI := Fin 14

def shape (u : ℝ) : Option YI → ℝ
  | none => 1
  | some i => 1 - Real.exp (-(rateY i*u))

theorem shape_nonneg {u : ℝ} (hu : 0 ≤ u) (i : Option YI) : 0 ≤ shape u i := by
  cases i with
  | none => exact zero_le_one
  | some i => exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg (certificate.y_pos i).le hu)))

theorem y_bounds (i : YI) : 1/256 ≤ rateY i ∧ rateY i ≤ 500 := by
  by_cases hi : i = 0
  · rw [hi,rateY_zero]; norm_num
  · exact ⟨le_trans (by norm_num) (rateY_range i hi).1,(rateY_range i hi).2⟩

/-- After multiplying by u, the pair differs from the common leading
shape by at most b u times the right prefactor, uniformly in the left rate. -/
theorem pair_y {a b u : ℝ} (hb : 0 < b) (ha : b < a) (hu : 0 < u) :
    |u * yukawaPair a b u - (1 - Real.exp (-(a*u))) * (b^2/(4*Real.pi))| ≤
      b*u * (b^2/(4*Real.pi)) := by
  have hp := hb.trans ha
  have hd := sub_pos.mpr ha
  have he := Real.exp_pos (-(b*u))
  have h1 : Real.exp (-(b*u)) ≤ 1 := Real.exp_le_one_iff.mpr (by simp [mul_nonneg hb.le hu.le])
  have h2 : Real.exp (-((a-b)*u)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  let z := a^2 / ((a+b)*(a-b)) * (Real.exp (-(b*u)) - Real.exp (-(a*u)))
  have hz : u*yukawaPair a b u = z * (b^2/(4*Real.pi)) := by
    rw [yukawaPair,min_eq_right ha.le,abs_of_neg (sub_neg.mpr ha),neg_sub,
      yukawaPhi_of_ne_zero (by positivity),neg_mul]
    have hx : Real.exp (-(a*u)) = Real.exp (-(b*u))*Real.exp (-((a-b)*u)) := by
      rw [← Real.exp_add]; congr 1; ring
    unfold z
    rw [hx]
    field_simp
  have lower : Real.exp (-(b*u)) - Real.exp (-(a*u)) ≤ z := by
    refine le_mul_of_one_le_left (sub_nonneg.mpr (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right ha.le hu.le)))) ?_
    rw [one_le_div (by positivity)]
    nlinarith only [sq_nonneg b]
  have upper : z ≤ 1 - Real.exp (-(a*u)) := by
    have hx : Real.exp (-(a*u)) = Real.exp (-(b*u))*Real.exp (-((a-b)*u)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 := mul_le_mul_of_nonneg_left
      (show 1 - Real.exp (-((a-b)*u)) ≤ (a-b)*u by linarith [Real.add_one_le_exp (-((a-b)*u))]) he.le
    have h4 : Real.exp (-(b*u)) - Real.exp (-(a*u)) ≤ Real.exp (-(b*u))*((a-b)*u) := by
      rw [hx]; linarith only [h3]
    have h5 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (b*u)) he.le
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h5
    have h6 : b*u*Real.exp (-(b*u)) ≤ 1 - Real.exp (-(b*u)) := by linarith only [h5]
    have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ (a+b)*(a-b) by positivity)
    have h8 := mul_le_mul_of_nonneg_left h4 (sq_nonneg b)
    have h9 : 0 ≤ a*b*(a-b)*u*Real.exp (-(b*u)) := by positivity
    unfold z
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [h7,h8,h9]
  rw [hz,← sub_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ b^2/(4*Real.pi))]
  refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_,?_⟩) (by positivity)
  · linarith only [lower,Real.add_one_le_exp (-(b*u))]
  · linarith only [upper,mul_pos hb hu]

theorem y_error {t u : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2^17) (hu : 0 < u)
    (i : Option YI) (j : YI) :
    |u*yukawaEntry6 rateY 1 t u i (some j) -
      shape u i * (rateY j ^ 2 * (t^2/(4*Real.pi)))| ≤
        rateY j ^ 3 * (u*t^3/(4*Real.pi)) := by
  have hp : 0 < rateY j := certificate.y_pos j
  have hq := mul_pos hp ht
  rw [show rateY j ^ 2 * (t^2/(4*Real.pi)) = (rateY j*t)^2/(4*Real.pi) by ring,
    show rateY j ^ 3 * (u*t^3/(4*Real.pi)) = rateY j*t*u*((rateY j*t)^2/(4*Real.pi)) by ring]
  cases i with
  | none =>
    rw [yukawaEntry6,shape,one_mul,yukawaSingle,neg_mul]
    rw [show u * ((rateY j*t)^2/(4*Real.pi*u)*Real.exp (-(rateY j*t*u))) =
      Real.exp (-(rateY j*t*u)) * ((rateY j*t)^2/(4*Real.pi)) by field_simp]
    rw [← sub_one_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (rateY j*t)^2/(4*Real.pi))]
    refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_,?_⟩) (by positivity)
    · linarith only [Real.add_one_le_exp (-(rateY j*t*u))]
    · linarith only [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (show 0 ≤ rateY j*t*u by positivity)),
        mul_pos hq hu]
  | some i =>
    rw [yukawaEntry6,mul_one,shape]
    apply pair_y hq _ hu
    exact (mul_le_mul (y_bounds j).2 ht' ht.le (by norm_num)).trans_lt
      (lt_of_lt_of_le (by norm_num) (y_bounds i).1)

def yError (i : ℕ) :=
  total (fun j => Dyad.mul (Dyad.gy i (j+1)) (Dyad.cube (Dyad.y j))) 14

theorem y_checked : yError 0 + total (fun i => yError (i+1)) 14 ≤ 3840000 * Dyad.D := by
  decide +kernel

theorem y_bound : (∑ i : Option YI, ∑ j : YI, Dyad.Y i (some j) * rateY j ^ 3) ≤ 3840000 := by
  have h (i : Option YI) : Dyad.Up (∑ j : YI, Dyad.Y i (some j) * rateY j ^ 3)
      (yError (Dyad.slot Fin.val i)) :=
    Dyad.Up.sum fun j => (Dyad.y_weight_up i (some j)).mul (Dyad.y_up j).three
  rw [Fintype.sum_option]
  have hu := ((h none).add (Dyad.Up.sum (g := fun i => yError (i+1)) fun i : YI => h (some i))).weaken y_checked
  simpa only [Dyad.nat_val,Nat.cast_ofNat] using hu.2

def yCoeff (t : ℝ) (i : Option YI) :=
  ∑ j : YI, field blocksY Fin.val t i j * rateY j ^ 2

theorem y_le {t u : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2^17) (hu : 0 < u) :
    u * (t * (∑ b, cBlockRealNonDirect (certificate.Y b) (yukawaEntry6 rateY) 1 t u)) ≤
    (∑ i : Option YI, shape u i * (yCoeff t i / (4*Real.pi))) * t^2 + 320000*(u*t^3) := by
  rw [show (∑ b, cBlockRealNonDirect (certificate.Y b) (yukawaEntry6 rateY) 1 t u) =
    ∑ b : Fin blocksY.length, cBlockRealNonDirect (decode Fin.val (block blocksY b.val))
      (yukawaEntry6 rateY) 1 t u by rfl,matrix_eq _ _ _ ht]
  refine le_trans ?_ (add_le_add (le_refl _) (show
    (∑ i : Option YI, ∑ j : YI, Dyad.Y i (some j) * rateY j ^ 3) * (u*t^3/(4*Real.pi)) ≤
      320000*(u*t^3) from ?_))
  · simp only [yCoeff,Finset.mul_sum,Finset.sum_mul,Finset.sum_div,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have h := transfer (show |field blocksY Fin.val t i j| ≤ Dyad.Y i (some j)
      from field_abs _ _ _ _ _) (y_error ht ht' hu i j)
    convert h using 1 <;> ring
  · refine (mul_le_mul_of_nonneg_right y_bound (by positivity : 0 ≤ u*t^3/(4*Real.pi))).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left Real.pi_gt_three.le (show 0 ≤ u*t^3 by positivity)]

end Stage7C.Full
