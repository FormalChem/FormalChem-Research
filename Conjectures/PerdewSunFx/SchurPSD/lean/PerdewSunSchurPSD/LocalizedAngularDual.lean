import PerdewSunSchurPSD.CoreTangent

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000

open MeasureTheory Filter Set
open scoped ComplexConjugate
noncomputable section
namespace PerdewSunSchurPSD

variable {N : ℕ} (γ : FiniteRankRDM N)

def featureGram {ι : Type*} [Fintype ι] (f : ι → Space → ℝ) (x y : Space) :=
  ∑ i, f i x * f i y

theorem finite_feature_pairing {ι : Type*} [Fintype ι] (f : ι → Space → ℝ)
    (ha : ∀ i, AdmissibleTest γ (fun x => f i x))
    (hi : ∀ i, Integrable fun z : PairSpace => f i z.1 * f i z.2 * exchangeHole γ z.1 z.2) :
    0 ≤ ∫ x, ∫ y, featureGram f x y * exchangeHole γ x y := by
  let K (i : ι) (z : PairSpace) := f i z.1 * f i z.2 * exchangeHole γ z.1 z.2
  have hx (i : ι) : 0 ≤ ∫ z, K i z := by
    rw [show (∫ z, K i z) = ∫ x, ∫ y, K i (x,y) from integral_prod (K i) (hi i)]
    have h := schur_psd_rank1_nonneg γ _ (ha i)
    have he (x y : Space) :
        (exchangeHole γ x y : ℂ) * (f i x : ℂ) * conj (f i y : ℂ) = (K i (x,y) : ℂ) := by
      simp [K,mul_comm,mul_left_comm,mul_assoc]
    simpa only [he,integral_complex_ofReal,Complex.ofReal_re] using h
  have e (x y : Space) : featureGram f x y * exchangeHole γ x y = ∑ i, K i (x,y) := by
    simp [featureGram,K,Finset.sum_mul]
  simp_rw [e]
  have ht : Integrable (fun z => ∑ i, K i z) := integrable_finsetSum _ (fun i _ => hi i)
  rw [← integral_prod (fun z => ∑ i, K i z) ht]
  change 0 ≤ ∫ z : PairSpace, ∑ i, K i z
  rw [integral_finsetSum Finset.univ (show ∀ i ∈ Finset.univ, Integrable (K i) from fun i _ => hi i)]
  exact Finset.sum_nonneg fun i _ => hx i

theorem finite_feature_dual {ι : Type*} [Fintype ι] (f : ι → Space → ℝ)
    (ha : ∀ i, AdmissibleTest γ (fun x => f i x))
    (hi : ∀ i, Integrable fun z : PairSpace => f i z.1 * f i z.2 * exchangeHole γ z.1 z.2)
    (μ : Space → ℝ) (hn : ∀ x, 0 ≤ μ x) (hd : DualIntegrable γ μ (featureGram f)) :
    exchangeMagnitude γ ≤ (∫ x, μ x * density γ x) +
      ∫ x, ∫ y, density γ x * density γ y * dualSlack μ (featureGram f) x y :=
  schur_psd_exchange_dual γ μ hn _ hd (finite_feature_pairing γ f ha hi)

theorem bounded_feature_dual {ι : Type*} [Fintype ι] (f : ι → Space → ℝ)
    (hm : ∀ i, Measurable (f i)) {B : ι → ℝ} (hb : ∀ i x, |f i x| ≤ B i)
    {μ : Space → ℝ} (hμ : Measurable μ) (hn : ∀ x, 0 ≤ μ x) {M : ℝ} (hM : ∀ x, μ x ≤ M)
    (hD : Integrable (hartreePair (density γ))) :
    exchangeMagnitude γ ≤ (∫ x, μ x * density γ x) +
      ∫ x, ∫ y, density γ x * density γ y * dualSlack μ (featureGram f) x y := by
  have hm' (i) : Measurable fun z : PairSpace => f i z.1 * f i z.2 :=
    ((hm i).comp measurable_fst).mul ((hm i).comp measurable_snd)
  have hb' (i x y) : |f i x * f i y| ≤ B i * B i := by
    rw [abs_mul]
    exact mul_le_mul (hb i x) (hb i y) (abs_nonneg _) ((abs_nonneg _).trans (hb i x))
  exact finite_feature_dual γ f (fun i => admissible_bounded_real γ (hm i) (hb i))
    (fun i => (exchangeHole_integrable γ).bdd_mul (hm' i).aestronglyMeasurable
      (.of_forall fun z => hb' i z.1 z.2)) μ hn
    (bounded_dual_integrable γ (EventuallyLE.refl _ _) hD hμ hn hM
      (Finset.measurable_fun_sum _ (fun i _ => hm' i))
      (fun x y => (Finset.abs_sum_le_sum_abs ..).trans
        (Finset.sum_le_sum fun i _ => hb' i x y)))

def unitDirection (x : Space) := if x = 0 then EuclideanSpace.single (0 : Fin 3) (1:ℝ)
  else ‖x‖⁻¹ • x

theorem unitDirection_properties :
    Measurable unitDirection ∧ (∀ x, ‖unitDirection x‖ = 1) ∧
    (∀ᵐ x : Space, unitDirection x = ‖x‖⁻¹ • x) := by
  refine ⟨Measurable.ite (measurableSet_singleton _) measurable_const
    (measurable_id.norm.inv.smul measurable_id), fun x => ?_,
    (volume.ae_ne 0).mono fun x h => by simp [unitDirection,h]⟩
  by_cases hx : x = 0
  · simp [unitDirection,hx]
  · simp [unitDirection,hx,norm_smul]

open Polynomial

-- Mathlib's shifted polynomial is P_n(1-2X).
private def pol (n : ℕ) := (shiftedLegendre n).map (Int.castRingHom ℝ)
def angularLegendre (n : ℕ) (x : ℝ) := (pol n).eval ((1-x)/2)

private theorem choose_step (n k : ℕ) :
    (n.choose k : ℝ) * (n+1:ℝ) = ((n+1).choose k : ℝ) * ((n:ℝ)+1-k) := by
  by_cases h : k ≤ n+1
  · have h' := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_mul_succ_eq n k)
    push_cast [Nat.cast_sub h] at h'
    exact h'
  · rw [Nat.choose_eq_zero_of_lt (show n < k by omega),
      Nat.choose_eq_zero_of_lt (show n+1 < k by omega)]
    simp

private theorem choose_next (n k : ℕ) :
    (n.choose (k+1) : ℝ) * (k+1:ℝ) = (n.choose k : ℝ) * ((n:ℝ)-k) := by
  by_cases h : k ≤ n
  · have h' := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub h] at h'
    exact h'
  · rw [Nat.choose_eq_zero_of_lt (show n < k+1 by omega),
      Nat.choose_eq_zero_of_lt (show n < k by omega)]
    simp

private theorem coeff_ratio (n k : ℕ) :
    ((n:ℝ)+1-k)*(pol (n+1)).coeff k = ((n:ℝ)+k+1)*(pol n).coeff k := by
  have h := congrArg (fun z : ℕ => (z:ℝ)) (Nat.add_one_mul_choose_eq (n+k) n)
  push_cast at h
  simp only [pol, coeff_map, coeff_shiftedLegendre, Int.coe_castRingHom, Int.cast_mul,
    Int.cast_pow, Int.cast_natCast, Int.cast_neg, Int.cast_one,
    show n+1+k = n+k+1 by omega]
  linear_combination
    -(-1:ℝ)^k * ((n+k+1).choose (n+1) : ℝ) * choose_step n k -
      (-1:ℝ)^k * (n.choose k : ℝ) * h

private theorem coeff_next (n k : ℕ) :
    ((k:ℝ)+1)^2*(pol n).coeff (k+1) =
    -((n:ℝ)-k)*((n:ℝ)+k+1)*(pol n).coeff k := by
  have h := congrArg (fun z : ℕ => (z:ℝ)) (Nat.choose_mul_succ_eq (n+k) n)
  push_cast [Nat.cast_sub (show n ≤ n+k+1 by omega)] at h
  simp only [pol, coeff_map, coeff_shiftedLegendre, Int.coe_castRingHom, Int.cast_mul,
    Int.cast_pow, Int.cast_natCast, Int.cast_neg, Int.cast_one, pow_succ, ← Nat.add_assoc]
  linear_combination
    -(-1:ℝ)^k * ((n+k+1).choose n : ℝ) * ((k:ℝ)+1) * choose_next n k +
    (-1:ℝ)^k * (n.choose k : ℝ) * ((n:ℝ)-k) * h

private theorem coeff_diff (n k : ℕ) :
    ((k:ℝ)+1)*((pol (n+1)).coeff (k+1) - (pol n).coeff (k+1)) =
    -2*((n:ℝ)+k+1)*(pol n).coeff k := by
  have h := coeff_next (n+1) k
  push_cast at h
  apply mul_left_cancel₀ (by positivity : (k:ℝ)+1 ≠ 0)
  linear_combination h - coeff_next n k - ((n:ℝ)+k+2)*coeff_ratio n k

private def slope (p : ℝ[X]) := C (-1/2:ℝ) * derivative p
private def axis : ℝ[X] := 1 + C (-2:ℝ) * X
private def mode (n : ℕ) : ℕ → ℝ[X]
  | 0 => pol n
  | m+1 => slope (mode n m)

private theorem coeff_axis (p : ℝ[X]) (k : ℕ) :
    (axis*slope p).coeff k = (slope p).coeff k + k*p.coeff k := by
  unfold axis
  rw [add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul]
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul,slope,coeff_C_mul,coeff_C_mul,coeff_derivative,coeff_derivative]
    push_cast
    ring

private theorem slope_axis (p : ℝ[X]) : slope (axis*p) = axis*slope p + p := by
  simp only [slope,axis,derivative_mul,map_add,derivative_C,derivative_X,derivative_one]
  have h : C (-1/2:ℝ) * C (-2:ℝ) = 1 := by rw [← C_mul]; norm_num
  linear_combination p * h

private theorem slope_step (p q : ℝ[X]) (b : ℝ) :
    slope (p + C b*q) = slope p + C b*slope q := by
  simp only [slope,map_add,derivative_mul,derivative_C]
  ring

private theorem mode_up (n m : ℕ) :
    mode (n+1) (m+1) = axis*mode n (m+1) + C ((n:ℝ)+1+m)*mode n m := by
  induction m with
  | zero =>
    simp only [mode,Nat.cast_zero,add_zero]
    ext k
    rw [coeff_add,coeff_C_mul,coeff_axis]
    simp only [slope,coeff_C_mul,coeff_derivative]
    linear_combination -1/2 * coeff_diff n k
  | succ m ih =>
    rw [mode, ih, slope_step, slope_axis]
    simp only [mode,Nat.cast_add,Nat.cast_one,map_add,map_one]
    ring

private theorem mode_down (n m : ℕ) :
    axis*mode (n+1) (m+1) = mode n (m+1) + C ((n:ℝ)+1-m)*mode (n+1) m := by
  induction m with
  | zero =>
    simp only [mode,Nat.cast_zero,sub_zero]
    ext k
    rw [coeff_add,coeff_C_mul,coeff_axis]
    simp only [slope,coeff_C_mul,coeff_derivative]
    linear_combination -1/2 * coeff_diff n k - coeff_ratio n k
  | succ m ih =>
    have e := congrArg slope ih
    rw [slope_axis,slope_step] at e
    simp only [mode,Nat.cast_add,Nat.cast_one,map_add,map_sub,map_one] at e ⊢
    linear_combination e

private def assocP (n m : ℕ) (x : ℝ) := (mode n m).eval ((1-x)/2)

private theorem up (n m : ℕ) (x : ℝ) :
    assocP (n+1) (m+1) x = x*assocP n (m+1) x + ((n:ℝ)+1+m)*assocP n m x := by
  unfold assocP
  rw [mode_up,eval_add,eval_mul,eval_mul,eval_C]
  simp only [axis,eval_add,eval_mul,eval_C,eval_one,eval_X]
  ring

private theorem down (n m : ℕ) (x : ℝ) :
    x*assocP (n+1) (m+1) x = assocP n (m+1) x + ((n:ℝ)+1-m)*assocP (n+1) m x := by
  have h := congrArg (Polynomial.eval ((1-x)/2)) (mode_down n m)
  simp only [axis,eval_add,eval_mul,eval_C,eval_one,eval_X] at h
  unfold assocP
  linear_combination h

private theorem mode_deg (n m : ℕ) : (mode n m).natDegree ≤ n-m := by
  induction m with
  | zero =>
    simpa only [mode,pol,natDegree_shiftedLegendre,Nat.sub_zero] using
      natDegree_map_le (f := Int.castRingHom ℝ) (p := shiftedLegendre n)
  | succ m ih =>
    rw [mode,slope]
    apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    exact (natDegree_derivative_le _).trans (by omega)

private theorem vanish {n m : ℕ} (h : n < m) (x : ℝ) : assocP n m x = 0 := by
  cases m with
  | zero => omega
  | succ m =>
    have h0 : (mode n m).natDegree = 0 := by have := mode_deg n m; omega
    simp [assocP, mode, slope, derivative_of_natDegree_zero h0]


private theorem shift (n m : ℕ) (x : ℝ) :
    assocP (n+2) (m+1) x =
    assocP n (m+1) x + (2*((n:ℝ)+1)+1)*assocP (n+1) m x := by
  rw [up (n+1) m,down n m]
  push_cast
  ring

private theorem stepY (n m : ℕ) (x : ℝ) :
    (1-x^2)*assocP (n+1) (m+1) x = ((n:ℝ)+1+m)*assocP n m x -
      ((n:ℝ)+1-m)*(x*assocP (n+1) m x) := by
  linear_combination up n m x - x * down n m x

private theorem recurrence (n m : ℕ) (x : ℝ) :
    ((n:ℝ)+2-m)*assocP (n+2) m x + ((n:ℝ)+1+m)*assocP n m x =
    (2*((n:ℝ)+1)+1)*x*assocP (n+1) m x := by
  have h := down (n+1) m x
  have g := up (n+1) m x
  push_cast at h g
  linear_combination x*g - h - stepY n m x

private def weight (n m : ℕ) : ℝ :=
  (Nat.factorial (n-m) : ℝ) / (Nat.factorial (n+m) : ℝ)

private theorem weight_pos (n m : ℕ) : 0 < weight n m := by
  unfold weight
  positivity

private theorem weight_step {n m : ℕ} (h : m ≤ n) :
    weight (n+1) m * ((n:ℝ)+m+1) = weight n m * ((n:ℝ)+1-m) := by
  unfold weight
  rw [show n+1-m = n-m+1 by omega, show n+1+m = n+m+1 by omega, Nat.factorial_succ,
    Nat.factorial_succ (n+m)]
  push_cast [Nat.cast_sub h]
  field_simp
  ring

private theorem weight_next {n m : ℕ} (h : m < n) :
    weight n (m+1) * ((n:ℝ)-m) * ((n:ℝ)+m+1) = weight n m := by
  unfold weight
  rw [show n+(m+1) = n+m+1 by omega, Nat.factorial_succ (n+m),
    show Nat.factorial (n-m) = (n-(m+1)+1)*Nat.factorial (n-(m+1)) by
      rw [← Nat.factorial_succ,show n-(m+1)+1 = n-m by omega]]
  push_cast [Nat.cast_sub (show m+1 ≤ n by omega)]
  field_simp
  ring

private def channel (n m : ℕ) (a b : ℝ) :=
  weight n m * assocP n m a * assocP n m b

private theorem channel_zero (n : ℕ) (a b : ℝ) :
    channel n 0 a b = assocP n 0 a * assocP n 0 b := by
  simp [channel, weight, (Nat.factorial_ne_zero n)]

private theorem channel_vanish {n m : ℕ} (h : n < m) (a b : ℝ) :
    channel n m a b = 0 := by simp [channel,vanish h]

private theorem zeroth_step (n : ℕ) (a b : ℝ) :
    ((n:ℝ)+2)*channel (n+2) 0 a b + ((n:ℝ)+1)*channel n 0 a b =
    (2*((n:ℝ)+1)+1)*(a*b*channel (n+1) 0 a b +
      (1-a^2)*(1-b^2)*channel (n+1) 1 a b) := by
  let L := (n:ℝ)+1
  have hl : 0 < L := by unfold L; positivity
  have hw : weight (n+1) 1 = 1/(L*(L+1)) := by
    have h := weight_next (n:=n+1) (m:=0) (by omega)
    simp only [Nat.cast_zero,sub_zero,add_zero,Nat.cast_add,Nat.cast_one] at h
    rw [show weight (n+1) 0 = 1 by simp [weight,Nat.factorial_ne_zero]]
      at h
    exact (eq_div_iff (by positivity)).2 (by rw [← mul_assoc]; exact h)
  have r (x : ℝ) : assocP (n+2) 0 x =
      ((2*L+1)*(x*assocP (n+1) 0 x) - L*assocP n 0 x)/(L+1) := by
    rw [eq_div_iff (by positivity)]
    unfold L
    have e := recurrence n 0 x
    simp only [Nat.cast_zero] at e
    linear_combination e
  have y (x : ℝ) : (1-x^2)*assocP (n+1) 1 x =
      L*(assocP n 0 x - x*assocP (n+1) 0 x) := by
    unfold L
    have e := stepY n 0 x
    simp only [Nat.cast_zero] at e
    linear_combination e
  simp only [channel_zero,r]
  rw [show (1-a^2)*(1-b^2)*channel (n+1) 1 a b =
    weight (n+1) 1 * ((1-a^2)*assocP (n+1) 1 a) * ((1-b^2)*assocP (n+1) 1 b) by
      unfold channel; ring,hw,y,y,show (n:ℝ)+2 = L+1 by unfold L; ring]
  change (L+1)*_ + L*_ = (2*L+1)*_
  field_simp
  ring

-- One Fourier mode of the three-term recurrence. The factors of l-m
-- make the identity valid at m=l, where the lower mode vanishes.
private theorem mode_algebra (l k U V Z W a b c d e : ℝ)
    (h1 : b*(l+k+1)=a*(l+1-k))
    (h2 : c*(l-k)^2=a*(l+k)*(l-k))
    (h3 : d=a*(l+1-k)*(l+k))
    (h4 : e*(l-k)^2*(l+k+1)=a*(l-k))
    (hp : 0 < l+k+1) :
    2*((l+1)*(b*((l-k)*U+(2*l+1)*Z)*((l-k)*V+(2*l+1)*W)) +
       l*(c*((l-k)*U)*((l-k)*V))) =
    (2*l+1)*(2*(a*((l-k)*U+(l+1-k)*Z)*((l-k)*V+(l+1-k)*W)) +
       d*Z*W + e*((l-k)*(2*k*U-(l+1-k)*Z))*((l-k)*(2*k*V-(l+1-k)*W))) := by
  apply mul_left_cancel₀ hp.ne'
  linear_combination
    2*(l+1)*((l-k)*U+(2*l+1)*Z)*((l-k)*V+(2*l+1)*W)*h1 +
    2*l*(l+k+1)*U*V*h2 - (2*l+1)*(l+k+1)*Z*W*h3 -
    (2*l+1)*(2*k*U-(l+1-k)*Z)*(2*k*V-(l+1-k)*W)*h4

private theorem positive_step (n m : ℕ) (h : m+1 ≤ n+1) (a b : ℝ) :
    2*(((n:ℝ)+2)*channel (n+2) (m+1) a b + ((n:ℝ)+1)*channel n (m+1) a b) =
    (2*((n:ℝ)+1)+1)*(2*(a*b*channel (n+1) (m+1) a b) + channel (n+1) m a b +
      (1-a^2)*(1-b^2)*channel (n+1) (m+2) a b) := by
  let l := (n:ℝ)+1
  let k := (m:ℝ)+1
  let U (x : ℝ) := assocP n (m+1) x / (l-k)
  let Z (x : ℝ) := assocP (n+1) m x
  have h1 : weight (n+2) (m+1)*(l+k+1) = weight (n+1) (m+1)*(l+1-k) := by
    simpa only [l,k,Nat.cast_add,Nat.cast_one] using weight_step h
  have h3 : weight (n+1) m = weight (n+1) (m+1)*(l+1-k)*(l+k) := by
    have w := weight_next (n:=n+1) (m:=m) (by omega)
    push_cast at w
    unfold l k
    linear_combination -w
  have h2 : weight n (m+1)*(l-k)^2 = weight (n+1) (m+1)*(l+k)*(l-k) := by
    rcases eq_or_lt_of_le h with he | hl
    · have e : l=k := by unfold l k; rw [show n=m by omega]
      simp [e]
    · have w := weight_step (n:=n) (m:=m+1) (by omega)
      push_cast at w
      unfold l k
      linear_combination -((n:ℝ)+1-(m+1))*w
  have h4 : weight (n+1) (m+2)*(l-k)^2*(l+k+1) = weight (n+1) (m+1)*(l-k) := by
    rcases eq_or_lt_of_le h with he | hl
    · have e : l=k := by unfold l k; rw [show n=m by omega]
      simp [e]
    · have w := weight_next hl
      push_cast at w
      unfold l k
      linear_combination ((n:ℝ)+1-(m+1))*w
  have hc (x : ℝ) : assocP n (m+1) x = (l-k)*U x := by
    rcases eq_or_lt_of_le h with he | hl
    · simp [U,vanish (show n < m+1 by omega)]
    · have e : k < l := by unfold k l; exact_mod_cast hl
      exact (mul_div_cancel₀ _ (sub_pos.mpr e).ne').symm
  have ht (x : ℝ) : assocP (n+2) (m+1) x = (l-k)*U x+(2*l+1)*Z x := by
    rw [shift,hc]
  have hx (x : ℝ) : x*assocP (n+1) (m+1) x = (l-k)*U x+(l+1-k)*Z x := by
    rw [down,hc]
    unfold l k Z
    ring
  have hy (x : ℝ) : (1-x^2)*assocP (n+1) (m+2) x =
      (l-k)*(2*k*U x-(l+1-k)*Z x) := by
    rw [stepY n (m+1) x, hc,hx]
    push_cast
    unfold l k
    ring
  rw [show a*b*channel (n+1) (m+1) a b =
      weight (n+1) (m+1)*(a*assocP (n+1) (m+1) a)*(b*assocP (n+1) (m+1) b) by
        unfold channel; ring,
    show (1-a^2)*(1-b^2)*channel (n+1) (m+2) a b =
      weight (n+1) (m+2)*((1-a^2)*assocP (n+1) (m+2) a)*((1-b^2)*assocP (n+1) (m+2) b) by
        unfold channel; ring, hx,hx,hy,hy,show (n:ℝ)+2 = l+1 by unfold l; ring]
  simp only [channel,ht,hc]
  exact mode_algebra l k (U a) (U b) (Z a) (Z b) _ _ _ _ _ h1 h2 h3 h4
    (by unfold l k; positivity)

private theorem last_step (n : ℕ) (a b : ℝ) :
    2*(((n:ℝ)+2)*channel (n+2) (n+2) a b + ((n:ℝ)+1)*channel n (n+2) a b) =
    (2*((n:ℝ)+1)+1)*(2*(a*b*channel (n+1) (n+2) a b) + channel (n+1) (n+1) a b +
      (1-a^2)*(1-b^2)*channel (n+1) (n+3) a b) := by
  have w : weight (n+2) (n+2)*(2*((n:ℝ)+1)+1)*(2*((n:ℝ)+2)) = weight (n+1) (n+1) := by
    unfold weight
    rw [show n+2+(n+2) = (n+1+(n+1))+1+1 by omega,
      Nat.factorial_succ,Nat.factorial_succ (n+1+(n+1))]
    simp only [Nat.sub_self,Nat.factorial_zero,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  rw [channel_vanish (show n < n+2 by omega),channel_vanish (show n+1 < n+2 by omega),
    channel_vanish (show n+1 < n+3 by omega)]
  simp only [channel,shift n (n+1),vanish (show n < n+2 by omega)]
  linear_combination
    (2*((n:ℝ)+1)+1)*assocP (n+1) (n+1) a*assocP (n+1) (n+1) b*w

private def fourier (n M : ℕ) (a b : ℝ) (g : ℕ → ℝ) :=
  channel n 0 a b + ∑ m ∈ Finset.range M, 2*channel n (m+1) a b*g (m+1)

private theorem pad (n M : ℕ) (h : n ≤ M) (a b : ℝ) (g : ℕ → ℝ) :
    fourier n M a b g = fourier n n a b g := by
  induction M,h using Nat.le_induction with
  | base => rfl
  | succ M h ih =>
    unfold fourier at *
    rw [Finset.sum_range_succ,channel_vanish (show n < M+1 by omega)]
    simpa using ih

private theorem telescope (f g : ℕ → ℝ) (u q : ℝ) (h : ∀ m,
    g (m+2) = 2*u*g (m+1) - q*g m) (M : ℕ) :
    (∑ m ∈ Finset.range M, ((f m + q*f (m+2))*g (m+1)-u*(2*f (m+1)*g (m+1)))) =
    f 0*g 1-q*f 1*g 0-(f M*g (M+1)-q*f (M+1)*g M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ,ih,h M]
    ring

private theorem fourier_rec (a b u : ℝ) (g : ℕ → ℝ) (g0 : g 0 = 1)
    (g1 : g 1 = u) (gr : ∀ m, g (m+2) = 2*u*g (m+1) - (1-a^2)*(1-b^2)*g m)
    (n : ℕ) :
    ((n:ℝ)+2)*fourier (n+2) (n+2) a b g + ((n:ℝ)+1)*fourier n n a b g =
    (2*((n:ℝ)+1)+1)*(a*b+u)*fourier (n+1) (n+1) a b g := by
  let f (m : ℕ) := channel (n+1) m a b
  let S (m : ℕ) := (f m + (1-a^2)*(1-b^2)*f (m+2))*g (m+1)
  have he := telescope f g u _ gr (n+2)
  have fz : f (n+2) = 0 := channel_vanish (by omega) a b
  have fz' : f (n+3) = 0 := channel_vanish (by omega) a b
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,g0,g1,fz,fz'] at he
  have hp (m : ℕ) (hm : m ∈ Finset.range (n+2)) :
      ((n:ℝ)+2)*(2*channel (n+2) (m+1) a b*g (m+1)) +
      ((n:ℝ)+1)*(2*channel n (m+1) a b*g (m+1)) =
      (2*((n:ℝ)+1)+1)*(a*b*(2*f (m+1)*g (m+1))+S m) := by
    unfold S f
    rw [Finset.mem_range] at hm
    rcases Nat.eq_or_lt_of_le (show m ≤ n+1 by omega) with rfl | ht
    · linear_combination g (n+2)*last_step n a b
    · linear_combination g (m+1)*positive_step n m (by omega) a b
  have hs := Finset.sum_congr rfl hp
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hs
  rw [← pad n (n+2) (by omega) a b g, ← pad (n+1) (n+2) (by omega) a b g]
  unfold fourier
  unfold S f at hs
  unfold f at he
  linear_combination zeroth_step n a b + hs + (2*((n:ℝ)+1)+1)*he

private theorem firstP (x : ℝ) : assocP 0 0 x = 1 ∧ assocP 1 0 x = x ∧ assocP 1 1 x = 1 := by
  norm_num [assocP,mode,slope,pol,shiftedLegendre,Finset.sum_range_succ]
  all_goals ring

private theorem addition (a b u : ℝ) (g : ℕ → ℝ) (g0 : g 0 = 1)
    (g1 : g 1 = u) (gr : ∀ m, g (m+2) = 2*u*g (m+1) - (1-a^2)*(1-b^2)*g m)
    (n : ℕ) : angularLegendre n (a*b+u) = fourier n n a b g := by
  change assocP n 0 (a*b+u) = _
  induction n using Nat.twoStepInduction with
  | zero =>
    simp [fourier,channel_zero,(firstP _).1]
  | one =>
    rw [(firstP _).2.1,fourier,channel_zero,(firstP _).2.1,(firstP _).2.1]
    norm_num [channel,weight,Nat.factorial,(firstP _).2.2,g1]
  | more n ih ih' =>
    have recP := recurrence n 0 (a*b+u)
    simp only [Nat.cast_zero,sub_zero,add_zero,ih,ih'] at recP
    apply mul_left_cancel₀ (by positivity : (n:ℝ)+2 ≠ 0)
    linear_combination recP - fourier_rec a b u g g0 g1 gr n


-- One zonal component and the cosine/sine components of orders 1,...,n.
abbrev AngularIndex (n : ℕ) := Option (Fin n × Bool)

theorem angular_index_card (n : ℕ) : Fintype.card (AngularIndex n) = 2*n+1 := by
  simp [AngularIndex,Nat.mul_comm]

private def planar (x : Space) : ℂ := (x 0 : ℂ) + (x 1 : ℂ)*Complex.I

def angularFeature (n : ℕ) (j : AngularIndex n) (x : Space) : ℝ :=
  match j with
  | none => assocP n 0 (x 2)
  | some (m,imaginary) =>
    let z := planar x ^ (m.val+1)
    Real.sqrt (2*weight n (m.val+1)) * assocP n (m.val+1) (x 2) *
      (if imaginary then z.im else z.re)

theorem angularFeature_continuous (n : ℕ) (j : AngularIndex n) :
    Continuous (angularFeature n j) := by
  have hp (m : ℕ) : Continuous (fun x : Space => assocP n m (x 2)) :=
    (mode n m).continuous.comp (by fun_prop)
  rcases j with _ | ⟨m,h⟩
  · exact hp _
  · cases h
    · exact (continuous_const.mul (hp _)).mul (by simp only [Bool.false_eq_true,↓reduceIte]; unfold planar; fun_prop)
    · exact (continuous_const.mul (hp _)).mul (by simp only [↓reduceIte]; unfold planar; fun_prop)

private theorem inner_planar (x y : Space) :
    inner ℝ x y = x 2*y 2 + (planar x * conj (planar y)).re := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,planar]
  ring

private theorem planar_norm {x : Space} (hx : ‖x‖ = 1) :
    ‖planar x‖^2 = 1 - x 2^2 := by
  have h := inner_planar x x
  rw [real_inner_self_eq_norm_sq,hx,Complex.mul_conj',← Complex.ofReal_pow,Complex.ofReal_re] at h
  linarith

private theorem real_pow_step (z : ℂ) (m : ℕ) :
    (z^(m+2)).re = 2*z.re*(z^(m+1)).re - ‖z‖^2*(z^m).re := by
  rw [pow_succ,pow_succ,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.mul_re,Complex.mul_im]
  ring

theorem angular_gram_identity (n : ℕ) {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angularLegendre n (inner ℝ x y) =
      ∑ j : AngularIndex n, angularFeature n j x * angularFeature n j y := by
  let z := planar x * conj (planar y)
  have gr (m : ℕ) : (z^(m+2)).re = 2*z.re*(z^(m+1)).re -
      (1-x 2^2)*(1-y 2^2)*(z^m).re := by
    rw [real_pow_step,show ‖z‖^2 = (1-x 2^2)*(1-y 2^2) by
      rw [← planar_norm hx,← planar_norm hy]
      simp [z,mul_pow]]
  rw [inner_planar,addition (x 2) (y 2) z.re (fun m => (z^m).re) (by simp) (by simp) gr,
    fourier,channel_zero,Fintype.sum_option,Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [Fintype.sum_bool]
  have hs := Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (weight_pos n (m.val+1)).le)
  simp only [angularFeature, Bool.false_eq_true, ↓reduceIte, z,mul_pow,← map_pow,
    Complex.mul_re, Complex.conj_re,Complex.conj_im,channel]
  linear_combination
    -(assocP n (m.val+1) (x 2) * assocP n (m.val+1) (y 2) *
      ((planar x^(m.val+1)).re * (planar y^(m.val+1)).re +
       (planar x^(m.val+1)).im * (planar y^(m.val+1)).im)) * hs

def angularScreen {ι : Type*} [Fintype ι] (ell : ι → ℕ) (h : ι → ℝ → ℝ)
    (x y : Space) : ℝ :=
  ∑ i, h i ‖x‖ * h i ‖y‖ * angularLegendre (ell i) (inner ℝ (unitDirection x) (unitDirection y))

theorem localized_angular_dual {ι : Type*} [Fintype ι] (ell : ι → ℕ) (h : ι → ℝ → ℝ)
    (hm : ∀ i, Measurable (h i)) {B : ι → ℝ} (hb : ∀ i r, 0 ≤ r → |h i r| ≤ B i)
    {μ : Space → ℝ} (hμ : Measurable μ) (hn : ∀ x, 0 ≤ μ x) {M : ℝ} (hM : ∀ x, μ x ≤ M)
    (hD : Integrable (hartreePair (density γ))) :
    exchangeMagnitude γ ≤ (∫ x, μ x * density γ x) +
      ∫ x, ∫ y, density γ x * density γ y * dualSlack μ (angularScreen ell h) x y := by
  let J := Σ i, AngularIndex (ell i)
  let f (j : J) (x : Space) := h j.1 ‖x‖ * angularFeature (ell j.1) j.2 (unitDirection x)
  obtain ⟨hd,hu,_⟩ := unitDirection_properties
  have hf (j : J) : Measurable (f j) := ((hm j.1).comp measurable_id.norm).mul
    ((angularFeature_continuous _ j.2).measurable.comp hd)
  have hc (j : J) := (isCompact_sphere (0:Space) 1).exists_bound_of_continuousOn
      (angularFeature_continuous _ j.2).continuousOn
  have hbf (j : J) (x : Space) : |f j x| ≤ B j.1 * (hc j).choose := by
    have hg := (hc j).choose_spec (unitDirection x) (mem_sphere_zero_iff_norm.mpr (hu x))
    unfold f
    rw [abs_mul]
    exact mul_le_mul (hb _ _ (norm_nonneg _)) hg (abs_nonneg _)
      ((abs_nonneg _).trans (hb _ _ (norm_nonneg x)))
  have e : angularScreen ell h = featureGram f := by
    funext x y
    unfold angularScreen featureGram
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [angular_gram_identity _ (hu x) (hu y),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [f]
    ring
  rw [e]
  exact bounded_feature_dual γ f hf hbf hμ hn hM hD

-- The three-term evaluator and uniform estimate used in radial error bounds.
theorem angular_legendre_recurrence (n : ℕ) (x : ℝ) :
    angularLegendre 0 x = 1 ∧ angularLegendre 1 x = x ∧
    angularLegendre (n+2) x =
      ((2*((n:ℝ)+1)+1)*x*angularLegendre (n+1) x - ((n:ℝ)+1)*angularLegendre n x) /
        ((n:ℝ)+2) := by
  refine ⟨(firstP x).1,(firstP x).2.1,?_⟩
  rw [eq_div_iff (by positivity)]
  change assocP (n+2) 0 x * _ = (2*((n:ℝ)+1)+1)*x*assocP (n+1) 0 x -
    ((n:ℝ)+1)*assocP n 0 x
  have h := recurrence n 0 x
  simp only [Nat.cast_zero] at h
  linear_combination h

theorem angular_legendre_bound (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |angularLegendre n x| ≤ 1 := by
  have h1 : angularLegendre n 1 = 1 := by
    simp [angularLegendre,pol,← coeff_zero_eq_eval_zero,coeff_shiftedLegendre]
  have hq : 0 ≤ 1-x^2 := by nlinarith [sq_abs x,abs_nonneg x]
  have h := addition x x (1-x^2) (fun m => (1-x^2)^m) (by simp) (by simp)
    (by intro m; ring) n
  rw [show x*x+(1-x^2)=1 by ring,h1,fourier,channel_zero] at h
  have hp : 0 ≤ ∑ m ∈ Finset.range n, 2*channel n (m+1) x x * (1-x^2)^(m+1) := by
    apply Finset.sum_nonneg
    intro m _
    rw [channel,mul_assoc (weight _ _), ← sq]
    have := weight_pos n (m+1)
    positivity
  change |assocP n 0 x| ≤ 1
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs,sq]
  linarith

end PerdewSunSchurPSD
