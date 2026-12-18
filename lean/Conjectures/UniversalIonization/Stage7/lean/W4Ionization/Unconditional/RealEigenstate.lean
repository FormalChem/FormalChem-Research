import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Binding
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombIonization.Variational.WeightedMass
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombIonization.Fermionic.Multiplier2
import Conjectures.UniversalIonization.Stage7.lean.W4Ionization.RealHamiltonian.Core.OAI.Analysis.CoulombIonization.RadialBounds.TruncationRadius

namespace W4Ionization.Unconditional

open RealHamiltonian OAI.CoulombAtom MeasureTheory
open scoped InnerProductSpace

noncomputable section
variable {N : ℕ}
attribute [local irreducible] H E fermionGraph fermionGraphValue coulombFormOperator
  graphComponent FermionMultiplier.apply FermionLipschitzMultiplier.apply

def WeakEigen (Z e : ℝ) (F : fermionGraph N) : Prop :=
  ∀ G : fermionGraph N, ⟪G, coulombFormOperator Z N F⟫_ℂ =
    (e : ℂ) * ⟪fermionGraphValue N G, fermionGraphValue N F⟫_ℂ

set_option maxHeartbeats 650000 in
theorem normalized_threshold_eigenstate {Z : ℕ} (h : HasEigenLeThreshold Z N) :
    ∃ e : ℝ, e ≤ E Z (N - 1) ∧ ∃ F : fermionGraph N,
      ‖fermionGraphValue N F‖ ^ 2 = 1 ∧ WeakEigen Z e F := by
  obtain ⟨e, he, u, hu, hg⟩ := h
  let a : ℂ := ((‖u‖⁻¹ : ℝ) : ℂ)
  have hn : ‖a • u‖ ^ 2 = 1 := by simp [a, norm_smul, hu]
  have hv := (H Z N).graph.smul_mem a hg
  change (a • u, a • (e : ℂ) • u) ∈ (H Z N).graph at hv
  rw [smul_comm a (e : ℂ)] at hv
  obtain ⟨F, hf, hF⟩ := (H_graph Z N (a • u) ((e : ℂ) • a • u)).mp hv
  have hm : ‖fermionGraphValue N F‖ ^ 2 = 1 := hf ▸ hn
  refine ⟨e, he, F, hm, ?_⟩
  intro G
  rw [hf]
  exact (hF G).trans (inner_smul_right (fermionGraphValue N G) (a • u) (e : ℂ))

theorem WeakEigen.smooth_pairing {Z e : ℝ} {F : fermionGraph N}
    (h : WeakEigen Z e F) (p : FermionMultiplier N) :
    (⟪p.apply F, coulombFormOperator Z N F⟫_ℂ).re = e * weightedMass F p.value := by
  rw [h (p.apply F)]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    p.value_weighted_pairing F]

theorem WeakEigen.lipschitz_pairing {Z e : ℝ} {F : fermionGraph N}
    (h : WeakEigen Z e F) (p : FermionLipschitzMultiplier N) :
    (⟪p.apply (p.apply F), coulombFormOperator Z N F⟫_ℂ).re =
      e * ‖fermionGraphValue N (p.apply F)‖ ^ 2 := by
  rw [h (p.apply (p.apply F))]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    p.value_pairing F]

theorem energy_eq_threshold_of_not_hasEigen {Z : ℕ} (hZ : 1 ≤ Z) (hN : 2 ≤ N)
    (h : ¬ HasEigenLeThreshold Z N) : E Z N = E Z (N - 1) :=
  (real_hvz_mono Z N (by omega)).eq_of_not_lt
    (fun hl => h (real_eigen_of_lt_threshold Z hZ N (by omega) hl))

/-- The configuration norm is the maximum of the electron radii. -/
def tailMass (F : fermionGraph N) (k : ℕ) : ℝ :=
  weightedMass F (fun x => if truncationRadius k < ‖x‖ then 1 else 0)

def cutState (F : fermionGraph N) (k : ℕ) : fermionGraph N :=
  (truncationMultiplier N k).apply F

theorem graph_sq_integrable (F : fermionGraph N) (s : Spins N) :
    Integrable (fun x => ‖graphComponent s none F x‖ ^ 2) :=
  (Lp.memLp _).norm.integrable_sq

theorem tail_integrable (F : fermionGraph N) (k : ℕ) (s : Spins N) :
    Integrable (fun x => (if truncationRadius k < ‖x‖ then (1 : ℝ) else 0) *
      ‖graphComponent s none F x‖ ^ 2) := by
  apply (graph_sq_integrable F s).bdd_mul (c := 1)
  · exact (Measurable.ite (measurableSet_lt measurable_const measurable_norm)
      measurable_const measurable_const).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x => by split <;> simp

theorem cutState_value_sq (F : fermionGraph N) (k : ℕ) (s : Spins N) :
    ∀ᵐ x, ‖graphComponent s none (cutState F k) x‖ ^ 2 =
      (truncationMultiplier N k).value x ^ 2 * ‖graphComponent s none F x‖ ^ 2 := by
  unfold cutState
  filter_upwards [(truncationMultiplier N k).apply_value F s] with x hx
  rw [hx, scaled_norm_sq]

theorem cut_sq_le_one (k : ℕ) (x : Configuration N) :
    (truncationMultiplier N k).value x ^ 2 ≤ 1 := by
  simpa using pow_le_pow_left₀ (abs_nonneg _) (truncation_value_le_one k x) 2

end
end W4Ionization.Unconditional
