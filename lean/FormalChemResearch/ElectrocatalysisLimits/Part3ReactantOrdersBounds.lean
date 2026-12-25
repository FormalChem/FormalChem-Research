/-
Copyright (c) 2026 Keqin Hu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Part III: pointwise slope comparison and the RDS-free reaction-order cone.
-/
module

public import FormalChemResearch.ElectrocatalysisLimits.Part3ReactantOrdersCore

@[expose] public section

namespace FormalChemResearch.ElectrocatalysisLimits

open Chemlib.Electrochemistry.TafelIdentifiability.Foundations
open scoped BigOperators Fin.NatCast

noncomputable section

variable {m q : ℕ} [NeZero m]

namespace ReactantOrderCycle

variable (p : ReactantOrderCycle m q)

/-! ### Pointwise slope comparison -/

theorem rMin_le_ratio (k : Fin q) (i : Fin m) :
    p.rMin k ≤ p.stoich i k / p.n i :=
  Finset.inf'_le (fun i : Fin m => p.stoich i k / p.n i) (Finset.mem_univ i)

theorem ratio_le_rMax (k : Fin q) (i : Fin m) :
    p.stoich i k / (p.alpha i * p.n i) ≤ p.rMax k :=
  Finset.le_sup' (fun i : Fin m => p.stoich i k / (p.alpha i * p.n i))
    (Finset.mem_univ i)

theorem rMin_nonneg (hn : ∀ i, 0 < p.n i) (k : Fin q)
    (hν : ∀ i, 0 ≤ p.stoich i k) : 0 ≤ p.rMin k := by
  unfold rMin
  exact Finset.le_inf' Finset.univ_nonempty
    (fun i : Fin m => p.stoich i k / p.n i)
    (fun i _ => div_nonneg (hν i) (hn i).le)

theorem rMax_nonneg (hn : ∀ i, 0 < p.n i) (hα0 : ∀ i, 0 < p.alpha i)
    (k : Fin q) (hν : ∀ i, 0 ≤ p.stoich i k) : 0 ≤ p.rMax k := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin m))
  have hval : 0 ≤ p.stoich i₀ k / (p.alpha i₀ * p.n i₀) :=
    div_nonneg (hν i₀) (mul_pos (hα0 i₀) (hn i₀)).le
  exact hval.trans (p.ratio_le_rMax k i₀)

theorem slopeY_ge_rMin_slopeX (hn : ∀ i, 0 < p.n i) (_hα0 : ∀ i, 0 < p.alpha i)
    (hα1 : ∀ i, p.alpha i ≤ 1) (k : Fin q) (hν : ∀ i, 0 ≤ p.stoich i k)
    (i j : Fin m) :
    p.rMin k * p.slopeX i j ≤ p.slopeY i j k := by
  have hmin0 : 0 ≤ p.rMin k := p.rMin_nonneg hn k hν
  have hterm_end : p.rMin k * (p.alpha i * p.n i) ≤ p.stoich i k := by
    have h1 : p.rMin k * p.n i ≤ p.stoich i k :=
      (le_div_iff₀ (hn i)).mp (p.rMin_le_ratio k i)
    have h2 : p.rMin k * (p.alpha i * p.n i) ≤ p.rMin k * p.n i := by
      apply mul_le_mul_of_nonneg_left _ hmin0
      nlinarith [hα1 i, hn i]
    linarith
  have hterm_mid : ∀ r : Fin ((i - j).val),
      p.rMin k * p.n (j + (r.val : Fin m)) ≤ p.stoich (j + (r.val : Fin m)) k := by
    intro r
    exact (le_div_iff₀ (hn _)).mp (p.rMin_le_ratio k _)
  calc
    p.rMin k * p.slopeX i j
        = p.rMin k * (p.alpha i * p.n i) +
            p.rMin k * (∑ r : Fin ((i - j).val), p.n (j + (r.val : Fin m))) := by
          unfold slopeX
          rw [mul_add]
    _ = p.rMin k * (p.alpha i * p.n i) +
            ∑ r : Fin ((i - j).val), p.rMin k * p.n (j + (r.val : Fin m)) := by
          rw [Finset.mul_sum]
    _ ≤ p.stoich i k +
            ∑ r : Fin ((i - j).val), p.stoich (j + (r.val : Fin m)) k :=
          add_le_add hterm_end (Finset.sum_le_sum fun r _ => hterm_mid r)
    _ = p.slopeY i j k := rfl

theorem slopeY_le_rMax_slopeX (hn : ∀ i, 0 < p.n i) (hα0 : ∀ i, 0 < p.alpha i)
    (hα1 : ∀ i, p.alpha i ≤ 1) (k : Fin q) (hν : ∀ i, 0 ≤ p.stoich i k)
    (i j : Fin m) :
    p.slopeY i j k ≤ p.rMax k * p.slopeX i j := by
  have hmax0 : 0 ≤ p.rMax k := p.rMax_nonneg hn hα0 k hν
  have hterm_end : p.stoich i k ≤ p.rMax k * (p.alpha i * p.n i) := by
    have hpos : 0 < p.alpha i * p.n i := mul_pos (hα0 i) (hn i)
    exact (div_le_iff₀ hpos).mp (p.ratio_le_rMax k i)
  have hterm_mid : ∀ r : Fin ((i - j).val),
      p.stoich (j + (r.val : Fin m)) k ≤ p.rMax k * p.n (j + (r.val : Fin m)) := by
    intro r
    have hpos : 0 < p.alpha (j + (r.val : Fin m)) * p.n (j + (r.val : Fin m)) :=
      mul_pos (hα0 _) (hn _)
    have h1 := (div_le_iff₀ hpos).mp (p.ratio_le_rMax k _)
    have h2 : p.rMax k * (p.alpha (j + (r.val : Fin m)) * p.n (j + (r.val : Fin m)))
        ≤ p.rMax k * p.n (j + (r.val : Fin m)) := by
      apply mul_le_mul_of_nonneg_left _ hmax0
      nlinarith [hα1 (j + (r.val : Fin m)), hn (j + (r.val : Fin m))]
    linarith
  calc
    p.slopeY i j k
        = p.stoich i k + ∑ r : Fin ((i - j).val), p.stoich (j + (r.val : Fin m)) k := rfl
    _ ≤ p.rMax k * (p.alpha i * p.n i) +
            ∑ r : Fin ((i - j).val), p.rMax k * p.n (j + (r.val : Fin m)) :=
          add_le_add hterm_end (Finset.sum_le_sum fun r _ => hterm_mid r)
    _ = p.rMax k * p.slopeX i j := by
          unfold slopeX
          rw [mul_add, Finset.mul_sum]

theorem rMin_mul_nTotal_le_N (hn : ∀ i, 0 < p.n i) (k : Fin q)
    (_hν : ∀ i, 0 ≤ p.stoich i k) : p.rMin k * p.nTotal ≤ p.N k := by
  have hterm : ∀ i, p.rMin k * p.n i ≤ p.stoich i k := by
    intro i
    exact (le_div_iff₀ (hn i)).mp (p.rMin_le_ratio k i)
  calc
    p.rMin k * p.nTotal
        = ∑ i, p.rMin k * p.n i := by
          unfold nTotal
          rw [Finset.mul_sum]
    _ ≤ ∑ i, p.stoich i k := Finset.sum_le_sum fun i _ => hterm i
    _ = p.N k := rfl

theorem N_le_rMax_mul_nTotal (hn : ∀ i, 0 < p.n i) (hα0 : ∀ i, 0 < p.alpha i)
    (hα1 : ∀ i, p.alpha i ≤ 1) (k : Fin q) (hν : ∀ i, 0 ≤ p.stoich i k) :
    p.N k ≤ p.rMax k * p.nTotal := by
  have hmax0 : 0 ≤ p.rMax k := p.rMax_nonneg hn hα0 k hν
  have hterm : ∀ i, p.stoich i k ≤ p.rMax k * p.n i := by
    intro i
    have hpos : 0 < p.alpha i * p.n i := mul_pos (hα0 i) (hn i)
    have h1 := (div_le_iff₀ hpos).mp (p.ratio_le_rMax k i)
    have h2 : p.rMax k * (p.alpha i * p.n i) ≤ p.rMax k * p.n i := by
      apply mul_le_mul_of_nonneg_left _ hmax0
      nlinarith [hα1 i, hn i]
    linarith
  calc
    p.N k = ∑ i, p.stoich i k := rfl
    _ ≤ ∑ i, p.rMax k * p.n i := Finset.sum_le_sum fun i _ => hterm i
    _ = p.rMax k * p.nTotal := by
          unfold nTotal
          rw [Finset.mul_sum]

/-! ### Weighted-average versions of the pointwise comparison -/

omit [NeZero m] in
theorem double_weighted_le {w X Y : Fin m → Fin m → ℝ} {c : ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (h : ∀ i j, c * X i j ≤ Y i j) :
    c * (∑ i, ∑ j, w i j * X i j) ≤ ∑ i, ∑ j, w i j * Y i j := by
  calc
    c * (∑ i, ∑ j, w i j * X i j)
        = ∑ i, ∑ j, w i j * (c * X i j) := by
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ ≤ ∑ i, ∑ j, w i j * Y i j :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (h i j) (hw i j)

omit [NeZero m] in
theorem double_le_weighted {w X Y : Fin m → Fin m → ℝ} {c : ℝ}
    (hw : ∀ i j, 0 ≤ w i j) (h : ∀ i j, Y i j ≤ c * X i j) :
    ∑ i, ∑ j, w i j * Y i j ≤ c * (∑ i, ∑ j, w i j * X i j) := by
  calc
    ∑ i, ∑ j, w i j * Y i j
        ≤ ∑ i, ∑ j, w i j * (c * X i j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (h i j) (hw i j)
    _ = c * (∑ i, ∑ j, w i j * X i j) := by
          simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring

/-- **C1 main theorem: reaction-order / transfer-coefficient rigidity.**
For every unicyclic mechanism with arbitrary unknown rate constants, positive
electron counts, transfer coefficients in `(0, 1]` and nonnegative stoichiometry,
the reaction order `p_k` and the apparent transfer coefficient `α_app` satisfy
`r_-^{(k)} α_app ≤ p_k ≤ r_+^{(k)} α_app` on the domain `u > 0` (including all
reverse steps and the near-equilibrium regime). -/
theorem unicyclic_order_alpha_coupling (p : ReactantOrderCycle m q) (k : Fin q)
    {η : ℝ} {σ : Fin q → ℝ}
    (hu : 0 < p.u η σ)
    (hn : ∀ i, 0 < p.n i)
    (hα : ∀ i, 0 < p.alpha i ∧ p.alpha i ≤ 1)
    (hν : ∀ i, 0 ≤ p.stoich i k) :
    p.rMin k * apparentAlpha p.f (fun t => p.flux t σ) η ≤
        reactionOrder (fun c _ => p.flux η (Function.update σ k (Real.log c)))
          (Real.exp (σ k)) η ∧
      reactionOrder (fun c _ => p.flux η (Function.update σ k (Real.log c)))
          (Real.exp (σ k)) η ≤
        p.rMax k * apparentAlpha p.f (fun t => p.flux t σ) η := by
  rw [p.unicyclic_apparentAlpha_gibbs hu, p.unicyclic_reactionOrder_gibbs k hu]
  have hw : ∀ i j, 0 ≤ p.gibbsWeight η σ i j :=
    fun i j => (p.gibbsWeight_pos η σ i j).le
  have hEpos : 0 < 1 / (Real.exp (p.u η σ) - 1) := by
    have := p.exp_pole_pos hu
    exact div_pos one_pos this
  constructor
  · have hN := p.rMin_mul_nTotal_le_N hn k hν
    have hY := p.slopeY_ge_rMin_slopeX hn (fun i => (hα i).1) (fun i => (hα i).2) k hν
    have hsum := double_weighted_le (m := m) (w := fun i j => p.gibbsWeight η σ i j)
      (X := fun i j => p.slopeX i j) (Y := fun i j => p.slopeY i j k)
      (c := p.rMin k) hw (fun i j => hY i j)
    unfold alphaApp orderApp
    calc
      p.rMin k * ((1 / (Real.exp (p.u η σ) - 1)) * p.nTotal +
            ∑ i, ∑ j, p.gibbsWeight η σ i j * p.slopeX i j)
          = (1 / (Real.exp (p.u η σ) - 1)) * (p.rMin k * p.nTotal) +
              p.rMin k * (∑ i, ∑ j, p.gibbsWeight η σ i j * p.slopeX i j) := by
            ring
      _ ≤ (1 / (Real.exp (p.u η σ) - 1)) * p.N k +
              ∑ i, ∑ j, p.gibbsWeight η σ i j * p.slopeY i j k :=
            add_le_add (mul_le_mul_of_nonneg_left hN hEpos.le) hsum
      _ = (1 / (Real.exp (p.u η σ) - 1)) * p.N k +
              ∑ i, ∑ j, p.gibbsWeight η σ i j * p.slopeY i j k := rfl
  · have hN := p.N_le_rMax_mul_nTotal hn (fun i => (hα i).1) (fun i => (hα i).2) k hν
    have hY := p.slopeY_le_rMax_slopeX hn (fun i => (hα i).1) (fun i => (hα i).2) k hν
    have hsum := double_le_weighted (m := m) (w := fun i j => p.gibbsWeight η σ i j)
      (X := fun i j => p.slopeX i j) (Y := fun i j => p.slopeY i j k)
      (c := p.rMax k) hw (fun i j => hY i j)
    unfold alphaApp orderApp
    calc
      (1 / (Real.exp (p.u η σ) - 1)) * p.N k +
            ∑ i, ∑ j, p.gibbsWeight η σ i j * p.slopeY i j k
          ≤ (1 / (Real.exp (p.u η σ) - 1)) * (p.rMax k * p.nTotal) +
              p.rMax k * (∑ i, ∑ j, p.gibbsWeight η σ i j * p.slopeX i j) :=
            add_le_add (mul_le_mul_of_nonneg_left hN hEpos.le) hsum
      _ = p.rMax k * ((1 / (Real.exp (p.u η σ) - 1)) * p.nTotal +
              ∑ i, ∑ j, p.gibbsWeight η σ i j * p.slopeX i j) := by
            ring

/-- **C1 equality case.** When `ν i k / n i` is a constant `c` and every transfer
coefficient equals `1`, the two-sided bound collapses to `p_k = c * α_app`. -/
theorem unicyclic_order_alpha_eq_of_const_ratio (p : ReactantOrderCycle m q) (k : Fin q)
    (c : ℝ) {η : ℝ} {σ : Fin q → ℝ}
    (hu : 0 < p.u η σ)
    (_hn : ∀ i, 0 < p.n i)
    (hα : ∀ i, p.alpha i = 1)
    (hν : ∀ i, p.stoich i k = c * p.n i) :
    reactionOrder (fun c' _ => p.flux η (Function.update σ k (Real.log c')))
        (Real.exp (σ k)) η = c * apparentAlpha p.f (fun t => p.flux t σ) η := by
  rw [p.unicyclic_reactionOrder_gibbs k hu, p.unicyclic_apparentAlpha_gibbs hu]
  have hN : p.N k = c * p.nTotal := by
    unfold N nTotal
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hν i
  have hY : ∀ i j, p.slopeY i j k = c * p.slopeX i j := by
    intro i j
    unfold slopeY slopeX
    rw [hα i]
    have hsum : ∑ r : Fin ((i - j).val), p.stoich (j + (r.val : Fin m)) k =
        c * ∑ r : Fin ((i - j).val), p.n (j + (r.val : Fin m)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => hν _
    rw [hν i, hsum]
    ring
  unfold orderApp alphaApp
  rw [hN]
  have hsumY : ∑ i, ∑ j, p.gibbsWeight η σ i j * p.slopeY i j k =
      c * (∑ i, ∑ j, p.gibbsWeight η σ i j * p.slopeX i j) := by
    simp only [hY]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsumY]
  ring

end ReactantOrderCycle

end

end FormalChemResearch.ElectrocatalysisLimits
