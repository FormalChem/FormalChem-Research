import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Conjectures.RefinedBMV.Phase6R1N1.Compositions
import Conjectures.RefinedBMV.Phase6R1N1.Holder
import Conjectures.RefinedBMV.Phase6R1N1.ContinuumLimit

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

namespace RefinedBMV.Phase6R1N1
open Matrix NormedSpace Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

noncomputable section
variable {d m n : ℕ}

private theorem sandwich (v : Fin d → ℂ) (X : Mat d) :
    vecMulVec v (star v) * X * vecMulVec v (star v) =
      (vecMulVec v (star v) * X).trace • vecMulVec v (star v) := by
  rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_comm,
    vecMulVec_smul]

private theorem trace_blocks (v : Fin d → ℂ) (X : Fin m → Mat d) (hm : 0 < m) :
    (List.ofFn fun j => vecMulVec v (star v) * X j).prod.trace =
      ∏ j, (vecMulVec v (star v) * X j).trace := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [List.ofFn_succ]
    | succ m =>
      rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ← ih (fun i => X i.succ) (by omega)]
      rw [List.ofFn_succ, List.prod_cons, ← mul_assoc, ← mul_assoc, sandwich,
        smul_mul_assoc, smul_mul_assoc, trace_smul, smul_eq_mul]

private theorem spectral_moment (A : Mat d) (hA : A.PosSemidef) (v : Fin d → ℂ) :
    ∃ w : Fin d → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ r : ℝ,
      (vecMulVec v (star v) * A ^ r).trace =
        ((∑ i, w i * hA.1.eigenvalues i ^ r : ℝ) : ℂ) := by
  let U : Mat d := hA.1.eigenvectorUnitary
  let u := Uᴴ *ᵥ v
  refine ⟨fun i => Complex.normSq (u i), fun _ => Complex.normSq_nonneg _, fun r => ?_⟩
  have hu : Uᴴ * vecMulVec v (star v) * U = vecMulVec u (star u) := by
    rw [mul_vecMulVec, vecMulVec_mul]
    simp only [u, star_mulVec, conjTranspose_conjTranspose]
  rw [CFC.rpow_eq_cfc_real hA.nonneg, hA.1.cfc_eq, IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]
  change (vecMulVec v (star v) * (U * diagonal
    (fun i => ((hA.1.eigenvalues i ^ r : ℝ) : ℂ)) * Uᴴ)).trace = _
  rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, hu, Matrix.trace,
    Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [diag_apply, mul_diagonal, vecMulVec_apply, Pi.star_apply,
    ← starRingEnd_apply (R := ℂ), Complex.mul_conj, Complex.ofReal_mul]

private theorem comp_bound (hm : 0 < m) (A : Mat d) (hA : A.PosSemidef)
    (v : Fin d → ℂ) (c : Fin m → ℕ) (hc : ∑ j, c j = n) :
    (((A ^ ((n : ℝ) / m) * vecMulVec v (star v)) ^ m).trace).re ≤
      ((List.finRange m).map (fun j => vecMulVec v (star v) * A ^ c j)).prod.trace.re := by
  obtain ⟨w, hw, he⟩ := spectral_moment A hA v
  have hn (k : ℕ) : (vecMulVec v (star v) * A ^ k).trace =
      ((∑ i, w i * hA.1.eigenvalues i ^ k : ℝ) : ℂ) := by
    simpa only [CFC.rpow_natCast A k hA.nonneg, Real.rpow_natCast] using he k
  rw [trace_mul_pow_comm, ← List.prod_replicate, ← List.ofFn_const,
    trace_blocks v (fun _ : Fin m => A ^ ((n : ℝ) / m)) hm,
    ← List.ofFn_eq_map, trace_blocks v (fun j => A ^ c j) hm]
  simp only [he, hn, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.ofReal_pow, ← Complex.ofReal_prod, Complex.ofReal_re]
  simpa only [hc] using weighted_holder hm _ w hA.eigenvalues_nonneg hw c

private theorem positive_case (hm : 0 < m) (A : Mat d) (hA : A.PosSemidef)
    (v : Fin d → ℂ) (n : ℕ) :
    (((A ^ ((n : ℝ) / m) * vecMulVec v (star v)) ^ m).trace).re ≤
      (wordAvg n m A (vecMulVec v (star v))).re := by
  have hcard : 0 < ((compositions n m).card : ℝ) := by
    rw [card_compositions n m hm]
    exact_mod_cast Nat.choose_pos (by omega)
  rw [wordAvg_eq_compAvg n m hm, ← card_compositions n m hm, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.re_sum, le_inv_mul_iff₀ hcard, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun c hc => comp_bound hm A hA v c (mem_compositions.mp hc)

theorem rankOne_E (d n m : ℕ) (hm : 2 ≤ m) (_hn : 1 ≤ n)
    (A : Mat d) (v : Fin d → ℂ) (σ : ℝ) (hA : A.PosSemidef) (hσ : Even m ∨ 0 ≤ σ) :
    (((A ^ ((n : ℝ) / m) * (σ • vecMulVec v (star v))) ^ m).trace).re ≤
      (wordAvg n m A (σ • vecMulVec v (star v))).re := by
  have hs : 0 ≤ σ ^ m := hσ.elim (fun h => h.pow_nonneg _) (fun h => pow_nonneg h _)
  have he := wordAvg_scale n m A (vecMulVec v (star v)) 1 σ
  rw [one_smul, one_pow, mul_one] at he
  rw [he, mul_smul_comm, smul_pow, trace_smul, Complex.smul_re, Complex.smul_re]
  exact mul_le_mul_of_nonneg_left (positive_case (by omega : 0 < m) A hA v n) hs

theorem rankOne_C (d m : ℕ) (hm : 2 ≤ m)
    (H : Mat d) (v : Fin d → ℂ) (σ : ℝ) (hH : H.IsHermitian) (hσ : Even m ∨ 0 ≤ σ) :
    (((exp ((m : ℝ)⁻¹ • H) * (σ • vecMulVec v (star v))) ^ m).trace).re ≤
      iteratedDeriv m (fun t : ℝ => (exp (H + t • (σ • vecMulVec v (star v)))).trace.re) 0 := by
  refine ge_of_tendsto (wordAvg_limit m H (σ • vecMulVec v (star v))) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have he := rankOne_E d n m hm hn _ v σ (exp_scaled_posDef H hH (n : ℝ)⁻¹).posSemidef hσ
  rwa [scaled_exp_rpow H hH hn] at he

-- The Taylor coefficient alone is too small, already in dimension one.
theorem rankOne_C_factorial_false :
    let v : Fin 1 → ℂ := fun _ => 1
    let B := vecMulVec v (star v)
    ¬ (((exp ((2 : ℝ)⁻¹ • (0 : Mat 1)) * B) ^ 2).trace).re ≤
      (1 / (Nat.factorial 2 : ℝ)) *
        iteratedDeriv 2 (fun t : ℝ => (exp ((0 : Mat 1) + t • B)).trace.re) 0 := by
  intro v B
  have hb : B = (1 : Mat 1) := by
    ext i j
    simp [B, v, vecMulVec_apply, Matrix.one_apply, Subsingleton.elim i j]
  have he : (fun t : ℝ => (exp ((0 : Mat 1) + t • B)).trace.re) = Real.exp := by
    funext t
    rw [hb, add_comm, exp_scalar_add]
    simp [trace_smul, -Complex.ofReal_exp]
  rw [he, iteratedDeriv_eq_iterate, Real.iter_deriv_exp, hb]
  norm_num [Nat.factorial]

end
end RefinedBMV.Phase6R1N1
