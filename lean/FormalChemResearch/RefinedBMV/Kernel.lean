module

public import FormalChemResearch.RefinedBMV.Resolvent

@[expose] public section
namespace FormalChemResearch.RefinedBMV
open PowerSeries Finset
noncomputable section

theorem geom_pow (x : ℝ) (n m : ℕ) :
    coeff n (geom x ^ (m+1)) = ((n+m).choose m:ℝ)*x^n := by
  induction m generalizing n with
  | zero => simp [geom]
  | succ m ih =>
    induction n with
    | zero => simp [geom]
    | succ n jh =>
      rw [pow_succ',geom_step,← pow_succ',jh,ih,Nat.add_succ (n+1) m,
        Nat.choose_succ_succ',Nat.cast_add,Nat.succ_add n m,Nat.add_succ n m,pow_succ]
      ring

theorem composition_count (n m : ℕ) :
    (finsuppAntidiag (univ : Finset (Fin (m+1))) n).card = (n+m).choose m := by
  have h := coeff_prod (fun _ : Fin (m+1) => geom (1:ℝ)) n univ
  rw [prod_const,card_univ,Fintype.card_fin,geom_pow] at h
  simp [geom] at h
  exact h.symm

variable {m : ℕ}

def defectKernel (x : Fin (m+1) → ℝ) (n : ℕ) : ℝ :=
  coeff n (∏ i, geom (x i)) / ((n+m).choose m:ℝ) -
    (∏ i, x i)^((n:ℝ)/(m+1:ℕ))

private theorem rotate_bound {x : Fin (m+1) → ℝ} (hx : ∀ i, 0 ≤ x i)
    {n : ℕ} (l : Fin (m+1) →₀ ℕ) (hl : l ∈ finsuppAntidiag univ n) :
    (∏ i, x i)^((n:ℝ)/(m+1:ℕ)) ≤
      (∑ i : Fin (m+1), ∏ j, x (i+j)^l j) / (m+1:ℕ) := by
  let z := fun i : Fin (m+1) => ∏ j, x (i+j)^l j
  have h := Real.geom_mean_le_arith_mean univ (fun _ => 1) z (by simp) (by simp; positivity)
    (fun i _ => prod_nonneg fun j _ => pow_nonneg (hx _) _)
  have he : ∏ i, z i = (∏ i, x i)^n := by
    unfold z
    rw [prod_comm]
    have e (j : Fin (m+1)) : (∏ i, x (i+j)^l j) = (∏ i, x i)^l j := by
      rw [← prod_pow]
      exact Equiv.prod_comp (Equiv.addRight j) (fun i => x i ^ l j)
    simp_rw [e]
    rw [prod_pow_eq_pow_sum,(mem_finsuppAntidiag.mp hl).1]
  simp only [Real.rpow_one,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,one_mul] at h
  rw [div_eq_mul_inv,Real.rpow_natCast_mul (prod_nonneg fun i _ => hx i)]
  exact h

theorem kernel_nonneg {x : Fin (m+1) → ℝ} (hx : ∀ i, 0 ≤ x i) (n : ℕ) :
    0 ≤ defectKernel x n := by
  have h := sum_le_sum (s := finsuppAntidiag univ n) fun l hl => rotate_bound hx l hl
  have he (i : Fin (m+1)) :
      (∑ l ∈ finsuppAntidiag univ n, ∏ j, x (i+j)^l j) =
      coeff n (∏ j, geom (x j)) := by
    rw [← Equiv.prod_comp (Equiv.addLeft i) (fun j => geom (x j)),coeff_prod]
    simp only [geom,coeff_mk,Equiv.coe_addLeft]
  rw [sum_const,composition_count,nsmul_eq_mul,← sum_div,sum_comm] at h
  simp_rw [he] at h
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)] at h
  rw [defectKernel,sub_nonneg,le_div_iff₀' (by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ n+m))]
  exact h

theorem kernel_constant {x : ℝ} (hx : 0 ≤ x) (n m : ℕ) :
    defectKernel (fun _ : Fin (m+1) => x) n = 0 := by
  have hc : (0:ℝ) < (n+m).choose m := by exact_mod_cast Nat.choose_pos (by omega : m ≤ n+m)
  rw [defectKernel,prod_const,prod_const,card_univ,Fintype.card_fin,geom_pow,
    mul_div_cancel_left₀ _ hc.ne',← Real.rpow_natCast_mul hx,mul_div_cancel₀ _ (by positivity),
    Real.rpow_natCast,sub_self]

end
end FormalChemResearch.RefinedBMV
