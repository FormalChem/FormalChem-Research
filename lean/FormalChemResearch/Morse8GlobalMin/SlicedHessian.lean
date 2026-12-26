module

public import FormalChemResearch.Morse8GlobalMin.Procrustes
public import Mathlib.Analysis.Calculus.TaylorIntegral

@[expose] public section
noncomputable section
namespace FormalChemResearch.Morse8GlobalMin

open scoped BigOperators
open Matrix Set MeasureTheory
open FormalChemResearch.Common

variable {d N K m : ℕ}
variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

def sliceEndpoint (K k : ℕ) : ℝ := (k : ℝ) / K

def sliceWeight (K k : ℕ) : ℝ := (2 * (K : ℝ) - 2 * (k : ℝ) - 1) / (2 * (K : ℝ) ^ 2)

private theorem integral_taylor_weight {a b c : ℝ} :
    (∫ t in a..b, (1 - t) * c) = c * (b - b ^ 2 / 2) - c * (a - a ^ 2 / 2) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    have hi := hasDerivAt_id t
    have hpoly : c * (1 - (2 * t ^ (2 - 1) * 1) / 2) = (1 - t) * c := by
      norm_num
      ring
    have hder := (hi.sub ((hi.pow 2).div_const 2)).const_mul c
    change HasDerivAt (fun b : ℝ => c * (b - b ^ 2 / 2))
      (c * (1 - (2 * t ^ (2 - 1) * 1) / 2)) t at hder
    exact hpoly ▸ hder
  · exact (by fun_prop : Continuous fun t : ℝ => (1 - t) * c).intervalIntegrable a b

theorem taylor_second_order_integral_remainder (f f' f'' : ℝ → ℝ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hc : ContinuousOn f'' (Icc (0 : ℝ) 1)) :
    (∫ t in (0 : ℝ)..1, (1 - t) * f'' t) = f 1 - f 0 - f' 0 := by
  have hinterval : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hc' : ContinuousOn f' (Icc (0 : ℝ) 1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun t : ℝ => 1 - t) (u' := fun _ => -1) (v := f') (v' := f'')
    (a := 0) (b := 1) (by fun_prop) (hinterval ▸ hc')
    (fun t _ => by simpa using (hasDerivAt_id t).const_sub 1)
    (fun t ht => hd t ⟨(by simpa using ht.1 : 0 < t).le, (by simpa using ht.2 : t < 1).le⟩)
    (continuous_const.intervalIntegrable _ _) ((hinterval ▸ hc).intervalIntegrable)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun t ht => hf t (hinterval ▸ ht))
    ((hinterval ▸ hc').intervalIntegrable)
  simp only [neg_one_mul, intervalIntegral.integral_neg, hFTC, sub_self, zero_mul,
    sub_zero, zero_sub, one_mul] at hIBP
  linarith only [hIBP]

private theorem weighted_integral_lower (g : ℝ → ℝ) (c : ℕ → ℝ) (hK : 0 < K)
    (hc : ContinuousOn g (Icc (0 : ℝ) 1))
    (hs : ∀ k < K, ∀ t ∈ Icc (sliceEndpoint K k) (sliceEndpoint K (k + 1)), c k ≤ g t) :
    ∑ k ∈ Finset.range K, sliceWeight K k * c k ≤ ∫ t in (0 : ℝ)..1, (1 - t) * g t := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have ha (k : ℕ) (hk : k < K) :
      sliceEndpoint K k ≤ sliceEndpoint K (k + 1) ∧
      Icc (sliceEndpoint K k) (sliceEndpoint K (k + 1)) ⊆ Icc (0 : ℝ) 1 := by
    unfold sliceEndpoint
    have hlast : ((k + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.succ_le_of_lt hk
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hKr.le,
      Icc_subset_Icc (by positivity) ((div_le_iff₀ hKr).2 (by simpa using hlast))⟩
  have hint (k : ℕ) (hk : k < K) :
      IntervalIntegrable (fun t : ℝ => (1 - t) * g t) volume
        (sliceEndpoint K k) (sliceEndpoint K (k + 1)) :=
    (((continuous_const.sub continuous_id).continuousOn.mul hc).mono
      (by simpa only [uIcc_of_le (ha k hk).1] using (ha k hk).2)).intervalIntegrable
  have hjoin := intervalIntegral.sum_integral_adjacent_intervals (a := sliceEndpoint K) hint
  have hstart : sliceEndpoint K 0 = 0 := by simp [sliceEndpoint]
  have hend : sliceEndpoint K K = 1 := by simp [sliceEndpoint, hKr.ne']
  rw [hstart, hend] at hjoin
  rw [← hjoin]
  apply Finset.sum_le_sum
  intro k hkm
  have hk := Finset.mem_range.mp hkm
  have hmono := intervalIntegral.integral_mono_on (ha k hk).1
    (f := fun t : ℝ => (1 - t) * c k) (g := fun t : ℝ => (1 - t) * g t)
    ((by fun_prop : Continuous fun t : ℝ => (1 - t) * c k).intervalIntegrable _ _)
    (hint k hk) (fun t ht => mul_le_mul_of_nonneg_left (hs k hk t ht)
      (sub_nonneg.mpr ((ha k hk).2 ht).2))
  convert hmono using 1
  rw [integral_taylor_weight]
  unfold sliceEndpoint sliceWeight
  push_cast
  field_simp
  ring

theorem taylor_second_order_integral_coercivity
    (f f' f'' : ℝ → ℝ) (c : ℕ → ℝ) (hK : 0 < K)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hc : ContinuousOn f'' (Icc (0 : ℝ) 1)) (hstat : f' 0 = 0)
    (hs : ∀ k < K, ∀ t ∈ Icc (sliceEndpoint K k) (sliceEndpoint K (k + 1)), c k ≤ f'' t) :
    ∑ k ∈ Finset.range K, sliceWeight K k * c k ≤ f 1 - f 0 := by
  simpa only [taylor_second_order_integral_remainder f f' f'' hf hd hc, hstat, sub_zero]
    using weighted_integral_lower f'' c hK hc hs

def integratedHessian (K : ℕ) (H : ℕ → Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑ k ∈ Finset.range K, sliceWeight K k • H k

private theorem quadratic_sum (s : Finset ℕ) (H : ℕ → Matrix ι ι ℝ) (v : ι → ℝ) :
    quadratic (∑ k ∈ s, H k) v = ∑ k ∈ s, quadratic (H k) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quadratic]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, quadratic_add, ih]

/-- A row-wise lower bound for the quadratic form of a real symmetric matrix. -/
def gershgorinMargin (A : Matrix ι ι ℝ) (i : ι) : ℝ := by
  classical
  exact A i i - ∑ j, if i = j then 0 else |A i j|

theorem gershgorin_lower_bound (A : Matrix ι ι ℝ) (hs : Aᵀ = A) (v : ι → ℝ) :
    (∑ i, gershgorinMargin A i * v i ^ 2) ≤ quadratic A v := by
  classical
  let w (i j : ι) : ℝ := if i = j then 0 else |A i j|
  have hA (i j : ι) : A i j = A j i :=
    (congrArg (fun B : Matrix ι ι ℝ => B i j) hs).symm
  have hw (i j : ι) : w i j = w j i := by simp [w, eq_comm, hA i j]
  have hterm (i j : ι) : (if i = j then A i i * v i ^ 2 else 0) -
      w i j * ((v i ^ 2 + v j ^ 2) / 2) ≤ v i * (A i j * v j) := by
    by_cases h : i = j
    · subst j
      simp [w, pow_two, mul_left_comm, mul_comm]
    · have hbound : |v i| * |v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
        nlinarith only [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
      have ha := mul_le_mul_of_nonneg_left hbound (abs_nonneg (A i j))
      have hn := neg_abs_le (v i * (A i j * v j))
      rw [abs_mul, abs_mul] at hn
      simp only [w, ite_eq_right h, zero_sub]
      linarith only [ha, hn, show |A i j| * (|v i| * |v j|) = |v i| * (|A i j| * |v j|) by ring]
  have hpairs : (∑ i, ∑ j, w i j * ((v i ^ 2 + v j ^ 2) / 2)) =
      ∑ i, (∑ j, w i j) * v i ^ 2 := by
    have hswap : (∑ i, ∑ j, w i j * v j ^ 2) = ∑ i, ∑ j, w i j * v i ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hw j i]
    simp only [add_div, mul_add, ← mul_div_assoc, Finset.sum_add_distrib, ← Finset.sum_div,
      hswap, ← Finset.sum_mul]
    ring
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
    (fun i _ => Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun j _ => hterm i j))
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hpairs,
    ← Finset.mul_sum] at hsum
  unfold gershgorinMargin quadratic dotProduct mulVec
  simp only [sub_mul, Finset.sum_sub_distrib]
  exact hsum

theorem gershgorin_posDef (A : Matrix ι ι ℝ) (hs : Aᵀ = A)
    (hd : ∀ i, 0 < gershgorinMargin A i) : A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by simpa only [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using hs) ?_
  intro v hv
  simp only [star_trivial]
  have ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hn
    exact hv (funext hn)
  exact (Finset.sum_pos' (fun j _ => mul_nonneg (hd j).le (sq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (hd i) (sq_pos_of_ne_zero hi)⟩).trans_le
      (gershgorin_lower_bound A hs v)

open scoped Matrix.Norms.Frobenius

private theorem frobNorm_eq_norm (A : Matrix ι κ ℝ) : frobNorm A = ‖A‖ := by
  rw [frobNorm, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  congr 1
  simp [frobSq, Real.norm_eq_abs, sq_abs]

/-- Each slice matrix bounds the directional Hessian in coordinates of the slice basis. -/
structure SlicedHessianCertificate (E : Points d N → ℝ) (Y : Points d N) (R : ℝ)
    (K : ℕ) (basis : Fin m → Points d N) where
  basis_slice : ∀ a, rigidSlice Y (basis a)
  span_slice : ∀ D, rigidSlice Y D → ∃ c : Fin m → ℝ, D = ∑ a, c a • basis a
  H : ℕ → Matrix (Fin m) (Fin m) ℝ
  symmetric : (integratedHessian K H)ᵀ = integratedHessian K H
  positive_margin : ∀ i, 0 < gershgorinMargin (integratedHessian K H) i
  smooth_on_segments : ∀ D, rigidSlice Y D → frobNorm D ≤ R →
    ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 E (Y + t • D)
  path_bounds : ∀ (D : Points d N) (c : Fin m → ℝ),
    D = ∑ a, c a • basis a → rigidSlice Y D → frobNorm D ≤ R →
    ∀ k < K, ∀ t ∈ Icc (sliceEndpoint K k) (sliceEndpoint K (k + 1)),
      quadratic (H k) c ≤ directionalHessian E (Y + t • D) D

theorem sliced_hessian_integral_coercivity {E : Points d N → ℝ} {Y : Points d N}
    {R : ℝ} {basis : Fin m → Points d N} (hK : 0 < K)
    (cert : SlicedHessianCertificate E Y R K basis) (hstat : Stationary E Y)
    {D : Points d N} {c : Fin m → ℝ} (hc : D = ∑ a, c a • basis a)
    (hs : rigidSlice Y D) (hR : frobNorm D ≤ R) :
    quadratic (integratedHessian K cert.H) c ≤ E (Y + D) - E Y := by
  have hsmooth := cert.smooth_on_segments D hs hR
  have hcont : ContinuousOn (fun t : ℝ => directionalHessian E (Y + t • D) D) (Icc 0 1) := by
    intro t ht
    have h := (hsmooth t ht).continuousAt_iteratedFDeriv (k := 2) (by norm_num)
    exact (h.comp (x := t) (by fun_prop)).continuousWithinAt.eval_const _
  have hsum := weighted_integral_lower _ (fun k => quadratic (cert.H k) c) hK hcont
    (cert.path_bounds D c hc hs hR)
  have hzero : (fderiv ℝ E Y) D = 0 := by
    have h := congrArg (fun L : Points d N →L[ℝ] ℝ => L D) hstat.2
    exact h.trans rfl
  have htaylor : E (Y + D) = E Y + ∫ t in (0 : ℝ)..1,
      (1 - t) * directionalHessian E (Y + t • D) D := by
    have ht := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) hsmooth
    norm_num [Finset.sum_range_succ (n := 1), Finset.range_one, iteratedFDeriv_zero_apply,
      iteratedFDeriv_one_apply, smul_eq_mul] at ht
    calc
      E (Y + D) = E Y + (fderiv ℝ E Y) D + (∫ t in (0 : ℝ)..1,
          (1 - t) * directionalHessian E (Y + t • D) D) := ht
      _ = _ := by rw [hzero, add_zero]
  rw [htaylor, add_sub_cancel_left]
  simpa only [integratedHessian, quadratic_sum, quadratic_smul] using hsum

theorem sliced_hessian_strict_minimum {E : Points d N → ℝ} {Y : Points d N}
    {R : ℝ} {basis : Fin m → Points d N} (hK : 0 < K)
    (cert : SlicedHessianCertificate E Y R K basis) (hstat : Stationary E Y)
    {D : Points d N} (hs : rigidSlice Y D) (hD : 0 < frobNorm D)
    (hR : frobNorm D ≤ R) :
    E Y < E (Y + D) := by
  obtain ⟨c, hc⟩ := cert.span_slice D hs
  have hc0 : c ≠ 0 := by
    intro hz
    simp [hz] at hc
    simp [hc, frobNorm_eq_norm] at hD
  have hp : 0 < quadratic (integratedHessian K cert.H) c :=
    (gershgorin_posDef _ cert.symmetric cert.positive_margin).dotProduct_mulVec_pos hc0
  exact sub_pos.mp (hp.trans_le (sliced_hessian_integral_coercivity hK cert hstat hc hs hR))


end FormalChemResearch.Morse8GlobalMin
