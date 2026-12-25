module

public import FormalChemResearch.RefinedBMV.SpectralReduction

@[expose] public section
namespace FormalChemResearch.RefinedBMV
open Matrix PowerSeries Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {d : ℕ}

def chain (B : Mat d) (j : Fin d) : (m : ℕ) → Fin d → (Fin m → Fin d) → ℂ
  | 0, i, _ => B i j
  | m+1, i, p => B i (p 0) * chain B j m (p 0) (Fin.tail p)

def cycleWeight (B : Mat d) {m : ℕ} (p : Fin (m+1) → Fin d) : ℂ :=
  chain B (p 0) m (p 0) (Fin.tail p)

variable {R : Type} [CommRing R]

private theorem chain_expansion (f : ℂ →+* R) (x : Fin d → R) (B : Mat d)
    (M : Matrix (Fin d) (Fin d) R) (h : ∀ i j, M i j = x i * f (B i j)) (j : Fin d)
    (m : ℕ) (i : Fin d) :
    (M^(m+1)) i j = ∑ p : Fin m → Fin d,
      (x i * ∏ k, x (p k)) * f (chain B j m i p) := by
  induction m generalizing i with
  | zero => simp [chain,h]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Fin d)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [ih,Finset.mul_sum,h]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,chain,
      Fin.tail_cons,map_mul]
    ring

theorem cycle_expansion (f : ℂ →+* R) (x : Fin d → R) (B : Mat d)
    (M : Matrix (Fin d) (Fin d) R) (h : ∀ i j, M i j = x i * f (B i j)) (m : ℕ) :
    (M^(m+1)).trace = ∑ p : Fin (m+1) → Fin d,
      (∏ k, x (p k)) * f (cycleWeight B p) := by
  rw [Matrix.trace,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Fin d)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply,chain_expansion f x B M h]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [cycleWeight,Fin.consEquiv_apply, Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
    Fin.tail_cons]

theorem word_paths (a : Fin d → ℝ) (B : Mat d) (m n : ℕ) :
    average (diagonal (fun i => (a i:ℂ))) B n (m+1) =
      ∑ p : Fin (m+1) → Fin d,
        (coeff n (∏ k, geom (a (p k))) / ((n+m).choose m:ℝ)) * (cycleWeight B p).re := by
  rw [trace_transfer,cycle_expansion PowerSeries.C (fun i => geom (a i:ℂ)) B _ (by intros; rfl),
    map_sum,Complex.re_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  have cast (r : ℝ) : geom (r:ℂ) = PowerSeries.map Complex.ofRealHom (geom r) := by
    ext l
    rw [coeff_map,geom,geom,coeff_mk,coeff_mk,map_pow]
    rfl
  simp_rw [cast]
  rw [← map_prod,coeff_mul_C,coeff_map]
  change (((_:ℝ):ℂ)*_).re / _ = _
  rw [Complex.re_ofReal_mul,div_mul_eq_mul_div]

theorem product_paths {a : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) (B : Mat d) (m : ℕ) (t : ℝ) :
    ((diagonal (fun i => ((a i^t:ℝ):ℂ)) * B)^(m+1)).trace.re =
      ∑ p : Fin (m+1) → Fin d, (∏ k, a (p k))^t * (cycleWeight B p).re := by
  rw [cycle_expansion (RingHom.id ℂ) (fun i => ((a i^t:ℝ):ℂ)) B _ (by
    intro i j; rw [diagonal_mul]; rfl), Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Complex.ofReal_prod,Complex.re_ofReal_mul,Real.finsetProd_rpow _ _ (fun i _ => ha (p i))]
  rfl

theorem defect_paths {A : Mat d} (ha : A.PosSemidef) (B : Mat d) (m n : ℕ) :
    average A B n (m+1) - ((A^((n:ℝ)/(m+1:ℕ))*B)^(m+1)).trace.re =
      ∑ p : Fin (m+1) → Fin d, defectKernel (ha.isHermitian.eigenvalues ∘ p) n *
        (cycleWeight (basisChange ha.isHermitian.eigenvectorUnitary B) p).re := by
  let U := ha.isHermitian.eigenvectorUnitary
  have e : average A B n (m+1) = average
      (diagonal (fun i => (ha.isHermitian.eigenvalues i:ℂ))) (basisChange U B) n (m+1) := by
    unfold average
    rw [← trace_change U (wordSum A B n (m+1)),word_map,
      show basisChange U A = diagonal (fun i => (ha.isHermitian.eigenvalues i:ℂ)) from
        ha.isHermitian.conjStarAlgAut_star_eigenvectorUnitary]
  rw [e,word_paths,← trace_change U ((_ * B)^(m+1)),map_pow,map_mul,power_basis ha,
    product_paths ha.eigenvalues_nonneg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by rw [defectKernel,sub_mul]; rfl

end
end FormalChemResearch.RefinedBMV
