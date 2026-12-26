module

public import FormalChemResearch.RefinedBMV.TwoLetters
public import FormalChemResearch.RefinedBMV.Stream.All
public import FormalChemResearch.RefinedBMV.Certificates.Batch50
public import FormalChemResearch.RefinedBMV.SignedALT
public import FormalChemResearch.RefinedBMV.Finite.Prefix

public section
namespace FormalChemResearch.RefinedBMV
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem refinedBMV_E1m_even_hermitian {d m : ℕ} (hm : 0 < m) (he : Even m)
    {A B : Mat d} (ha : A.PosSemidef) (hb : B.IsHermitian) :
    ((A^(1/(m:ℝ))*B)^m).trace.re ≤ average A B 1 m := by
  rw [average_swap,average_single,trace_mul_comm (B^m)]
  exact trace_root_mul_pow_signed ha hb (Or.inl he) hm

theorem tail_of_residuals (ht : ∀ q i, Newton.Residuals q i) (n : ℕ) (hn : 51 ≤ n) :
    ConjectureE 3 n 5 :=
  conjectureE_of_strictCharts (Clearing.charts (by omega) fun q i => Newton.tail_chart (ht q i) hn)

theorem continuum_of_residuals (ht : ∀ q i, Newton.Residuals q i)
    {H B : Mat 3} (hh : H.IsHermitian) (hb : B.PosSemidef) : 0 ≤ continuousDefect 5 H B :=
  continuum_of_E (by decide) ((eventually_ge_atTop 51).mono (tail_of_residuals ht)) hh hb

private theorem prefix_of_charts
    (hp : ∀ n : ℕ, 3 ≤ n → n ≤ 50 → ∀ q : Fin 7, q < 4 → ∀ i, Clearing.ClearedBound n q i)
    (n : ℕ) (hn : 0 < n) (hN : n ≤ 50) :
    ConjectureE 3 n 5 := by
  by_cases h : n = 1
  · subst n
    exact refinedBMV_E1m_psd _ _ (by decide)
  by_cases h₂ : n = 2
  · subst n
    exact refinedBMV_E2m_psd _ _ (by decide)
  apply conjectureE_of_strictCharts
  apply Clearing.charts hn
  intro q i
  rcases lt_or_ge q 4 with hq|hq
  · exact hp n (by omega) hN q hq i
  · exact Radix.fixed_units hn hN hq i

theorem quintic_prefix (n : ℕ) (hn : 0 < n) (hN : n ≤ 50) :
    ConjectureE 3 n 5 :=
  prefix_of_charts Finite.fixed_prefix n hn hN

theorem quintic_L_prefix (n : ℕ) (hn : 0 < n) (hN : n ≤ 50) :
    ConjectureL 3 n 5 :=
  conjectureL_of_E (by decide) (quintic_prefix n hn hN)

theorem quintic_L_swap_prefix (n : ℕ) (hn : 0 < n) (hN : n ≤ 50) :
    ConjectureL 3 5 n :=
  conjectureL_swap (quintic_L_prefix n hn hN)

theorem quintic_of_prefix_and_residuals
    (hp : ∀ n : ℕ, 3 ≤ n → n ≤ 50 → ∀ q : Fin 7, q < 4 → ∀ i, Clearing.ClearedBound n q i)
    (ht : ∀ q i, Newton.Residuals q i) :
    (∀ n : ℕ, 0 < n → ConjectureE 3 n 5) ∧
    (∀ n : ℕ, 0 < n → ConjectureL 3 n 5) ∧
    (∀ n : ℕ, 0 < n → ConjectureL 3 5 n) ∧
    (∀ H B : Mat 3, H.IsHermitian → B.PosSemidef → 0 ≤ continuousDefect 5 H B) := by
  have e (n : ℕ) (hn : 0 < n) : ConjectureE 3 n 5 := by
    rcases le_or_gt n 50 with h|h
    · exact prefix_of_charts hp n hn h
    · exact tail_of_residuals ht n h
  have l (n : ℕ) (hn : 0 < n) := conjectureL_of_E (by decide : 0 < 5) (e n hn)
  exact ⟨e,l,fun n hn => conjectureL_swap (l n hn),fun _ _ => continuum_of_residuals ht⟩

theorem quintic_of_residuals
    (ht : ∀ q i, Newton.Residuals q i) :
    (∀ n : ℕ, 0 < n → ConjectureE 3 n 5) ∧
    (∀ n : ℕ, 0 < n → ConjectureL 3 n 5) ∧
    (∀ n : ℕ, 0 < n → ConjectureL 3 5 n) ∧
    (∀ H B : Mat 3, H.IsHermitian → B.PosSemidef → 0 ≤ continuousDefect 5 H B) :=
  quintic_of_prefix_and_residuals Finite.fixed_prefix ht

theorem quintic_of_interior
    (ht : ∀ q i, Newton.InteriorResiduals q i) :
    (∀ n : ℕ, 0 < n → ConjectureE 3 n 5) ∧
    (∀ n : ℕ, 0 < n → ConjectureL 3 n 5) ∧
    (∀ n : ℕ, 0 < n → ConjectureL 3 5 n) ∧
    (∀ H B : Mat 3, H.IsHermitian → B.PosSemidef → 0 ≤ continuousDefect 5 H B) :=
  quintic_of_residuals fun q i => Newton.residuals_of_interior (ht q i)

theorem quintic_of_inner_bounds (h : Sweep.Remaining) :
    (∀ n : ℕ, 0 < n → ConjectureE 3 n 5) ∧
    (∀ n : ℕ, 0 < n → ConjectureL 3 n 5) ∧
    (∀ n : ℕ, 0 < n → ConjectureL 3 5 n) ∧
    (∀ H B : Mat 3, H.IsHermitian → B.PosSemidef → 0 ≤ continuousDefect 5 H B) := by
  have he (n : ℕ) (hn : 0 < n) : ConjectureE 3 n 5 := by
    rcases le_or_gt n 50 with hN|hN
    · exact quintic_prefix n hn hN
    · exact conjectureE_of_strictCharts (Clearing.charts hn (Sweep.charts h.assemble hN))
  have hl (n : ℕ) (hn : 0 < n) := conjectureL_of_E (by decide : 0 < 5) (he n hn)
  exact ⟨he,hl,fun n hn => conjectureL_swap (hl n hn),
    fun _ _ => continuum_of_E (by decide) ((eventually_gt_atTop 0).mono he)⟩

theorem quintic_all :
    (∀ n : ℕ, 0 < n → ConjectureE 3 n 5) ∧
    (∀ n : ℕ, 0 < n → ConjectureL 3 n 5) ∧
    (∀ n : ℕ, 0 < n → ConjectureL 3 5 n) ∧
    (∀ H B : Mat 3, H.IsHermitian → B.PosSemidef → 0 ≤ continuousDefect 5 H B) :=
  quintic_of_inner_bounds Stream.completion

end FormalChemResearch.RefinedBMV
