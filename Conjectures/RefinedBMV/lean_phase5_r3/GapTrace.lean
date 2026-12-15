import GapMoments
import QuadraticTrace

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000
namespace RefinedBMV.Phase5R3
open Matrix NormedSpace Mirror Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d k n m : ℕ}

private theorem sum_cons {R V : Type*} [AddCommMonoid R] [Fintype V]
    {k : ℕ} (f : (Fin (k+1) → V) → R) :
    ∑ p, f p = ∑ i, ∑ q : Fin k → V, f (Fin.cons i q) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => V)).sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem prod_entry (k : ℕ) (M : Fin (k+1) → (Mat d)) (i j : Fin d) :
    (List.ofFn M).prod i j =
      ∑ p : Fin k → Fin d, ∏ t, M t (Fin.cons (α := fun _ => Fin d) i p t) (Fin.snoc (α := fun _ => Fin d) p j t) := by
  induction k generalizing i with
  | zero =>
    simp [List.ofFn_succ, Fin.snoc, Fin.cons]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply, sum_cons]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    rw [← Fin.cons_snoc_eq_snoc_cons]
    conv_rhs => rw [Fin.prod_univ_succ]
    simp

private theorem trace_prod_path {m : ℕ} (hm : 1 ≤ m) (M : Fin m → (Mat d)) :
    (List.ofFn M).prod.trace =
      ∑ p : Fin m → Fin d, ∏ j, M j (p j) (p (finRotate m j)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Matrix.trace, sum_cons]
  apply Finset.sum_congr rfl
  intro i _
  simpa [Matrix.diag, Fin.snoc_eq_cons_rotate] using prod_entry k M i i

private theorem pathWeight_rotate {m : ℕ} (B : (Mat d)) (p : Fin m → Fin d) :
    pathWeight B p = ∏ j, B (p j) (p (finRotate m j)) := by
  apply Finset.prod_congr rfl
  intro j _
  congr 2
  have := j.neZero
  rw [finRotate_apply]
  exact Fin.ext (by simp [Fin.val_add, Nat.add_mod])

private theorem complex_path_re {m : ℕ} (B : (Mat d)) (p : Fin m → Fin d) (v : Fin m → ℝ) :
    (∏ j, B (p j) (p (finRotate m j)) * (v j : ℂ)).re =
    (pathWeight B p).re * ∏ j, v j := by
  rw [Finset.prod_mul_distrib, ← pathWeight_rotate, ← Complex.ofReal_prod]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]


def blockTrace (K B : Mat d) (a : Fin m → ℕ) : ℝ :=
  ((List.ofFn (fun j => B * K^a j)).prod.trace).re

def gapTrace (K B : Mat d) (r : ℝ) (t : Fin m → ℝ) : ℝ :=
  ((List.ofFn (fun j => B * exp ((r * t j) • K))).prod.trace).re

def rotSpectrum {K : Mat d} (hK : K.IsHermitian) (p : Fin m → Fin d) (j : Fin m) :=
  hK.eigenvalues (p (finRotate m j))

def rotatedB {K : Mat d} (hK : K.IsHermitian) (B : Mat d) :=
  Unitary.conjStarAlgAut ℂ _ (star hK.eigenvectorUnitary) B

def onPaths {K : Mat d} (hK : K.IsHermitian) (B : Mat d) (m : ℕ) :
    ((Fin m → ℝ) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ p : Fin m → Fin d, (pathWeight (rotatedB hK B) p).re * f (rotSpectrum hK p)
  map_add' f g := by simp [mul_add, sum_add_distrib]
  map_smul' r f := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem paths_block {K : Mat d} (hK : K.IsHermitian) (B : Mat d)
    (hm : 1 ≤ m) (a : Fin m → ℕ) :
    onPaths hK B m (monomial a) = blockTrace K B a := by
  let U := star hK.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ _ U
  have hd : e K = diagonal (Complex.ofReal ∘ hK.eigenvalues) :=
    hK.conjStarAlgAut_star_eigenvectorUnitary
  have he : blockTrace K B a = blockTrace (e K) (e B) a := by
    unfold blockTrace
    rw [← trace_conj U (List.ofFn (fun j => B * K^a j)).prod, List.ofFn_eq_map,
      List.ofFn_eq_map, map_list_prod, List.map_map]
    simp only [e, Function.comp_def, map_mul, map_pow]
  rw [he, hd, blockTrace, trace_prod_path hm, Complex.re_sum]
  symm
  refine sum_congr rfl fun p _ => ?_
  simpa [monomial, Matrix.diagonal_pow, Matrix.mul_diagonal, Function.comp_def, rotSpectrum,
    rotatedB, e, U] using complex_path_re (e B) p (fun j => (rotSpectrum hK p j)^a j)

theorem paths_gap {K : Mat d} (hK : K.IsHermitian) (B : Mat d)
    (hm : 1 ≤ m) (r : ℝ) (t : Fin m → ℝ) :
    onPaths hK B m (fun x => Real.exp (r * ∑ j, t j * x j)) = gapTrace K B r t := by
  let U := star hK.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ _ U
  have hd : e K = diagonal (Complex.ofReal ∘ hK.eigenvalues) :=
    hK.conjStarAlgAut_star_eigenvectorUnitary
  have ec : Continuous e := by
    simp only [e]
    exact (continuous_const.mul continuous_id).mul continuous_const
  have ep (s : ℝ) : e (exp (s • K)) =
      diagonal (fun i => (Real.exp (s * hK.eigenvalues i) : ℂ)) := by
    rw [map_exp_of_mem_ball (𝕂 := ℝ) e ec (s • K) (by rw [expSeries_radius_eq_top]; exact edist_lt_top _ _), ← algebraMap_smul ℂ s K, map_smul, hd, ← diagonal_smul,
      Matrix.exp_diagonal]
    congr 1
    funext i
    simp [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  have he : gapTrace K B r t =
      ((List.ofFn (fun j => e B * e (exp ((r * t j) • K)))).prod.trace).re := by
    unfold gapTrace
    rw [← trace_conj U (List.ofFn (fun j => B * exp ((r * t j) • K))).prod,
      List.ofFn_eq_map, List.ofFn_eq_map, map_list_prod, List.map_map]
    simp only [e, Function.comp_def, map_mul]
  rw [he, trace_prod_path hm, Complex.re_sum]
  symm
  refine sum_congr rfl fun p _ => ?_
  simp only [ep, Matrix.mul_diagonal, mul_sum, Real.exp_sum, ← mul_assoc]
  exact complex_path_re (e B) p (fun j => Real.exp (r * t j * rotSpectrum hK p j))

def pathMoment {K : Mat d} (hK : K.IsHermitian) (B : Mat d) (t : Fin m → ℝ) (k : ℕ) :=
  onPaths hK B m (fun x => (∑ j, t j * x j)^k)

theorem moment_blocks {K : Mat d} (hK : K.IsHermitian) (B : Mat d)
    (hm : 1 ≤ m) (t : Fin m → ℝ) (k : ℕ) :
    pathMoment hK B t k = ∑ a ∈ compositions k m, gapWeight t a * blockTrace K B a := by
  have he : (fun x : Fin m → ℝ => (∑ j, t j * x j)^k) =
      ∑ a ∈ compositions k m, gapWeight t a • monomial a := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact weighted_power x t k
  rw [pathMoment, he, map_sum]
  exact sum_congr rfl fun a _ => by rw [map_smul, paths_block hK B hm, smul_eq_mul]

theorem gapTrace_series {K : Mat d} (hK : K.IsHermitian) (B : Mat d)
    (hm : 1 ≤ m) (r : ℝ) (t : Fin m → ℝ) :
    HasSum (fun k => r^k / k.factorial * pathMoment hK B t k) (gapTrace K B r t) := by
  rw [← paths_gap hK B hm]
  let x (p : Fin m → Fin d) := ∑ j, t j * rotSpectrum hK p j
  let w (p : Fin m → Fin d) := (pathWeight (rotatedB hK B) p).re
  have h (p : Fin m → Fin d) :
      HasSum (fun k : ℕ => r^k / k.factorial * (w p * x p^k))
        (w p * Real.exp (r * x p)) := by
    rw [Real.exp_eq_exp_ℝ]
    refine ((exp_series_hasSum_exp' (𝕂 := ℝ) (r * x p)).mul_left (w p)).congr_fun fun k => ?_
    rw [smul_eq_mul, mul_pow]
    ring
  refine (hasSum_sum (s := univ) (fun p _ => h p)).congr_fun fun k => ?_
  change r^k / k.factorial * (∑ p, w p * x p^k) = _
  rw [mul_sum]

end
end RefinedBMV.Phase5R3
