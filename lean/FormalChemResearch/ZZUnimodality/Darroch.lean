module

public import FormalChemResearch.ZZUnimodality.Catacondensed
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section
noncomputable section
namespace FormalChemResearch.ZZ
open Polynomial Finset

def factor (m : ℕ) : ℕ[X] := C (1+m) + C m * X

theorem factor_succ (p : ℕ[X]) (m k : ℕ) :
    (p*factor m).coeff (k+1) = p.coeff (k+1)*(1+m) + p.coeff k*m := by
  rw [factor, mul_add, ← mul_assoc, coeff_add, coeff_mul_C, coeff_mul_X, coeff_mul_C]

def Falls (p : ℕ[X]) : Prop :=
  ∀ k, p.coeff (k+1) ≤ p.coeff k → p.coeff (k+2) ≤ p.coeff (k+1)

theorem rises_deleted {p : ℕ[X]} (h : Falls p) {m k : ℕ}
    (hr : (p*factor m).coeff (k+1) < (p*factor m).coeff (k+2)) :
    p.coeff k < p.coeff (k+1) := by
  rw [factor_succ, factor_succ p m (k+1)] at hr
  by_contra! hd
  exact hr.not_ge (Nat.add_le_add (Nat.mul_le_mul_right _ (h k hd)) (Nat.mul_le_mul_right _ hd))

theorem falls_mul {p : ℕ[X]} (h : Falls p) (m : ℕ) : Falls (p*factor m) := by
  intro k hk
  by_contra! hr
  have h1 := rises_deleted h hr
  rw [factor_succ] at hk
  have h2 := Nat.mul_lt_mul_of_pos_right h1 (show 0 < 1+m by omega)
  cases k with
  | zero =>
    have e : (p*factor m).coeff 0 = p.coeff 0*(1+m) := by simp [factor]
    omega
  | succ k =>
    have h0 : p.coeff k < p.coeff (k+1) := lt_of_not_ge fun he => h1.not_ge (h k he)
    rw [factor_succ] at hk
    exact (Nat.add_lt_add_of_lt_of_le h2 (Nat.mul_le_mul_right _ h0.le)).not_ge hk

variable {ι : Type} [DecidableEq ι] (s : Finset ι) (m : ι → ℕ)

def comparison := ∏ i ∈ s, factor (m i)

theorem falls_comparison : Falls (comparison s m) := by
  induction s using Finset.induction_on with
  | empty =>
    intro k _
    simp [comparison, coeff_one]
  | @insert i s hi ih =>
    rw [comparison, prod_insert hi, mul_comm]
    exact falls_mul ih _

theorem comparison_step (k : ℕ) :
    (comparison s m).coeff (k+1)*(k+1) =
      ∑ i ∈ s, (comparison (s.erase i) m).coeff k * m i := by
  have h := coeff_derivative (comparison s m) k
  rw [Nat.cast_id] at h
  rw [← h, comparison, derivative_prod_finset, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  simp [comparison, factor, derivative_mul]

def priceSum : ℝ := ∑ i ∈ s, (m i:ℝ)/(1+2*(m i:ℝ))

theorem price_pos_of_rise {k : ℕ} (h : (comparison s m).coeff k < (comparison s m).coeff (k+1)) :
    ∃ i ∈ s, 0 < m i := by
  by_contra! hn
  have he := comparison_step s m k
  rw [Finset.sum_eq_zero (fun i hi => by rw [Nat.eq_zero_of_le_zero (hn i hi), mul_zero])] at he
  exact (Nat.mul_pos (Nat.zero_lt_of_lt h) (Nat.succ_pos _)).ne' he

theorem rise_price {k : ℕ} (h : (comparison s m).coeff k < (comparison s m).coeff (k+1)) :
    (k:ℝ) < priceSum s m := by
  obtain ⟨i,hi,hmi⟩ := price_pos_of_rise s m h
  cases k with
  | zero =>
    rw [Nat.cast_zero,priceSum]
    exact Finset.sum_pos' (fun _ _ => by positivity) ⟨i,hi,by positivity⟩
  | succ k =>
    let P := comparison s m
    let D := fun j => comparison (s.erase j) m
    have rel (j : ι) (hj : j ∈ s) : P = D j * factor (m j) :=
      (Finset.prod_erase_mul _ _ hj).symm
    have aux (j : ι) (hj : j ∈ s) :
        (D j).coeff k * (1+2*m j) < P.coeff (k+1) := by
      change P.coeff (k+1) < P.coeff (k+2) at h
      rw [rel j hj] at h ⊢
      have ht := rises_deleted (falls_comparison _ _) h
      rw [factor_succ]
      nlinarith
    have hp : 0 < (P.coeff (k+1):ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (aux i hi)
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [mul_comm,priceSum,Finset.sum_mul]
    have eq : (P.coeff (k+1):ℝ)*(↑(k+1:ℕ):ℝ) =
        ∑ j ∈ s, ((D j).coeff k:ℝ)*m j := by exact_mod_cast comparison_step s m k
    rw [eq]
    have row (j : ι) (hj : j ∈ s) (hm : 0 < m j) :
        ((D j).coeff k:ℝ)*m j < (m j:ℝ)/(1+2*(m j:ℝ)) * P.coeff (k+1) := by
      have ht : ((D j).coeff k:ℝ)*(1+2*(m j:ℝ)) < P.coeff (k+1) := by exact_mod_cast aux j hj
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
      linarith [mul_lt_mul_of_pos_left ht (show (0:ℝ) < m j by exact_mod_cast hm)]
    apply Finset.sum_lt_sum _ ⟨i,hi,row i hi hmi⟩
    intro j hj
    rcases Nat.eq_zero_or_pos (m j) with hz|hz
    · simp [hz]
    · exact (row j hj hz).le

theorem darroch :
    ∃ h : ℕ, (∀ j < h, (comparison s m).coeff j < (comparison s m).coeff h) ∧
      (∀ j, (comparison s m).coeff j ≤ (comparison s m).coeff h) ∧
      (h:ℝ)-1 < priceSum s m := by
  let P := comparison s m
  have hd : ∃ j, P.coeff (j+1) ≤ P.coeff j :=
    ⟨P.natDegree,by rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _)]; exact Nat.zero_le _⟩
  let h := Nat.find hd
  have up (j : ℕ) (hj : j < h) : P.coeff j < P.coeff (j+1) :=
    lt_of_not_ge (Nat.find_min hd hj)
  have left (j : ℕ) (hj : j < h) : P.coeff j < P.coeff h := by
    have hh : ∀ n ≥ j+1, n ≤ h → P.coeff j < P.coeff n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact fun _ => up _ hj
      | succ n _ ih => exact fun he => (ih (by omega)).trans (up _ he)
    exact hh h hj le_rfl
  refine ⟨h,left,?_,?_⟩
  · intro j
    rcases lt_or_ge j h with hj|hj
    · exact (left j hj).le
    have hr : P.coeff j ≤ P.coeff h ∧ P.coeff (j+1) ≤ P.coeff j := by
      induction j, hj using Nat.le_induction with
      | base => exact ⟨le_rfl,Nat.find_spec hd⟩
      | succ n _ ih => exact ⟨ih.2.trans ih.1,falls_comparison s m n ih.2⟩
    exact hr.1
  · cases he : h with
    | zero =>
      have hn : 0 ≤ priceSum s m := Finset.sum_nonneg fun _ _ => by positivity
      simp only [Nat.cast_zero]
      linarith
    | succ j =>
      simpa using rise_price s m (up j (by omega))

end FormalChemResearch.ZZ
