import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.Unconditional.RealWeightedRemoval

/-!
# He⁻ weighted removal — conditional Stage 7 interface

For three electrons at nuclear charge two, the removal bounds assume a weak
eigenstate `WeakEigen 2 e F` with `e ≤ E 2 2`. Equality at the neutral helium
threshold is allowed. The form identity and the truncation limits use only
the graph state and, for convergence to unit mass, its normalization.

Starting from `HasEigenLeThreshold 2 3`, `he3_threshold_truncation_limit`
provides one normalized witness for both limits. Stage 7 must still establish
a positive lower bound for the screened expression on the same cut states.
`he3_not_hasEigen_of_screened_margin` makes this assumption explicit.
The exclusion of He⁻ remains conditional in Stage 6.
-/

namespace W4Ionization.Unconditional

open Filter OAI.CoulombAtom RealHamiltonian
open scoped InnerProductSpace Topology

attribute [local irreducible] E energy fermionGraph fermionGraphValue
  FermionMultiplier.apply coulombFormOperator

variable {e β : ℝ} {F : fermionGraph 3} {S : ℝ → ℝ} {B : ℝ}

/-- The commutator identity holds for any smooth fermionic multiplier. -/
theorem he3_weighted_commutator (hF : WeakEigen 2 e F) (k : ℕ) (p : FermionMultiplier 3) :
    (⟪p.apply (cutState F k), coulombFormOperator 2 3 (cutState F k)⟫_ℂ).re -
      e * weightedMass (cutState F k) p.value = commutatorError k p F :=
  weighted_commutator hF k p

/-- Split the weighted form into the three coordinate terms, the potential
and the two-electron core contributions before using the energy bound. -/
theorem he3_removal_form_identity (β : ℝ) (k : ℕ) (F : fermionGraph 3) :
    let u := cutState F k
    (⟪(weightMultiplier 3 β k).apply u, coulombFormOperator 2 3 u⟫_ℂ).re =
      qBetaSum 2 β u + weightedMass u (removalPotential 2 β) +
        ∑ i, weightedCoreDensity 2 u i (coordWeight k i) :=
  removal_form_identity 2 β k F

private theorem he3_variational_bound (he : e ≤ E 2 2) : e ≤ energy 2 2 := by
  simpa only [Nat.cast_ofNat] using he.trans_eq (E_eq_variational 2 2)

/-- Use the neutral spectral threshold for both the deleted core and the
constant part of the quadratic weight. -/
theorem he3_weighted_removal (hβ : 0 < β) (hF : WeakEigen 2 e F) (he : e ≤ E 2 2)
    (k : ℕ) :
    let u := cutState F k
    qBetaSum 2 β u + weightedMass u (removalPotential 2 β) -
      β * E 2 2 * ‖fermionGraphValue 3 u‖ ^ 2 ≤ removalConstant β 3 * tailMass F k :=
  weighted_removal (n := 2) (by norm_num) hβ hF (he3_variational_bound he) he k

/-- A continuous screen bounded on nonnegative radii leaves the same tail
error after redistribution between the form and the potential. -/
theorem he3_screened_weighted_removal (hβ : 0 < β) (hF : WeakEigen 2 e F)
    (he : e ≤ E 2 2) (hS : Continuous S) (hB : ∀ r, 0 ≤ r → ‖S r‖ ≤ B) (k : ℕ) :
    let u := cutState F k
    qBetaScreenedSum 2 β S u + weightedMass u (screenedPotential 2 β S) -
      β * E 2 2 * ‖fermionGraphValue 3 u‖ ^ 2 ≤ removalConstant β 3 * tailMass F k :=
  screened_weighted_removal (n := 2) (by norm_num) hβ hF (he3_variational_bound he) he hS hB k

/-- The three-electron mass outside the truncation region vanishes. -/
theorem he3_tailMass_tendsto_zero (F : fermionGraph 3) :
    Tendsto (tailMass F) atTop (𝓝 0) :=
  tailMass_tendsto_zero F

/-- The cut states recover the full mass of a normalized graph state. -/
theorem he3_cutState_mass_tendsto (F : fermionGraph 3) (hn : ‖fermionGraphValue 3 F‖ ^ 2 = 1) :
    Tendsto (fun k => ‖fermionGraphValue 3 (cutState F k)‖ ^ 2) atTop (𝓝 1) :=
  cutState_mass_tendsto F hn

/-- Extract a single normalized weak eigenstate and both limits needed to
compare a lower bound proportional to the cut mass with the tail error. -/
theorem he3_threshold_truncation_limit (h : HasEigenLeThreshold 2 3) :
    ∃ e : ℝ, e ≤ E 2 2 ∧ ∃ F : fermionGraph 3,
      ‖fermionGraphValue 3 F‖ ^ 2 = 1 ∧ WeakEigen 2 e F ∧
      Tendsto (tailMass F) atTop (𝓝 0) ∧
      Tendsto (fun k => ‖fermionGraphValue 3 (cutState F k)‖ ^ 2) atTop (𝓝 1) := by
  obtain ⟨e, he, F, hn, hF⟩ := normalized_threshold_eigenstate h
  rw [Nat.cast_ofNat] at hF
  exact ⟨e, he, F, hn, hF, he3_tailMass_tendsto_zero F, he3_cutState_mass_tendsto F hn⟩

/-- A fixed positive margin per unit cut mass excludes an eigenvalue at or
below the neutral threshold. The starting cutoff may depend on the witness. -/
theorem he3_not_hasEigen_of_screened_margin (hβ : 0 < β) (hS : Continuous S)
    (hB : ∀ r, 0 ≤ r → ‖S r‖ ≤ B) {δ : ℝ} (hδ : 0 < δ)
    (hmargin : ∀ (e : ℝ) (F : fermionGraph 3), e ≤ E 2 2 → ‖fermionGraphValue 3 F‖ ^ 2 = 1 →
      WeakEigen 2 e F → ∀ᶠ k in atTop,
        let u := cutState F k
        δ * ‖fermionGraphValue 3 u‖ ^ 2 ≤
          qBetaScreenedSum 2 β S u + weightedMass u (screenedPotential 2 β S) -
            β * E 2 2 * ‖fermionGraphValue 3 u‖ ^ 2) :
    ¬ HasEigenLeThreshold 2 3 := by
  intro h
  obtain ⟨e, he, F, hn, hF, htail, hmass⟩ := he3_threshold_truncation_limit h
  have hlim := le_of_tendsto_of_tendsto (hmass.const_mul δ)
    (htail.const_mul (removalConstant β 3)) (by
      filter_upwards [hmargin e F he hn hF] with k hk
      exact le_trans hk (he3_screened_weighted_removal hβ hF he hS hB k))
  rw [mul_one, mul_zero] at hlim
  exact hδ.not_ge hlim

end W4Ionization.Unconditional
