module

public import FormalChemResearch.UniversalIonization.Spectral.RealWeightedRemoval
public import FormalChemResearch.UniversalIonization.Operator.Ionization.IntegratedStability

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace AtomicIonization.Unconditional

open MeasureTheory Filter OAI.CoulombAtom
open scoped Topology InnerProductSpace ContDiff

noncomputable section
variable {N : ℕ}

set_option maxHeartbeats 1000000
attribute [-simp] graphComponent_apply
attribute [local irreducible] graphComponent graphFormVector FermionMultiplier.apply
  coulombFormOperator fermionGraph weakGraph fermionGraphValue energy formEnergy

def hpsMoment (p : ℝ) (x : Configuration N) : ℝ := ∑ i, ‖x i‖ ^ p

/-- The factor 1/2 in the ordered Coulomb integral disappears for unordered pairs. -/
def hpsPair (s : ℝ) (x : Configuration N) : ℝ :=
  ∑ i, ∑ j, if i < j then (‖x i‖ ^ s + ‖x j‖ ^ s) / ‖x i - x j‖ else 0

def hpsExpectation (u : FormVector N) (w : Configuration N → ℝ) : ℝ :=
  ∑ σ, ∫ x, w x * ‖u.value σ x‖ ^ 2

theorem hpsExpectation_graph (F : fermionGraph N) (w : Configuration N → ℝ) :
    hpsExpectation (graphFormVector F) w = weightedMass F w := by
  simp only [hpsExpectation, graphFormVector_value_eq, weightedMass]

def hpsMomentAt (p : ℝ) (F : fermionGraph N) : ℝ := weightedMass F (hpsMoment p)

def hpsPairAt (s : ℝ) (F : fermionGraph N) : ℝ := weightedMass F (hpsPair s)

theorem hpsMoment_nonneg (p : ℝ) (x : Configuration N) : 0 ≤ hpsMoment p x :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

theorem hpsMoment_le {p R : ℝ} (hp : 0 ≤ p) (x : Configuration N) (h : ∀ i, ‖x i‖ ≤ R) :
    hpsMoment p x ≤ N * R ^ p := by
  simpa only [hpsMoment, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ => Real.rpow_le_rpow (norm_nonneg _) (h i) hp

theorem hpsMoment_ge (p : ℝ) (x : Configuration N) (i : Fin N) :
    ‖x i‖ ^ p ≤ hpsMoment p x :=
  Finset.single_le_sum (f := fun j => ‖x j‖ ^ p)
    (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ i)

theorem hpsPair_ordered (s : ℝ) (x : Configuration N) :
    hpsPair s x = (1/2 : ℝ) * ∑ i, ∑ j,
      if i ≠ j then (‖x i‖ ^ s + ‖x j‖ ^ s) / ‖x i - x j‖ else 0 :=
  sum_pairs_half _ (fun i j => by rw [add_comm, norm_sub_rev])

theorem hpsPair_ordered_half (s : ℝ) (x : Configuration N) :
    hpsPair s x = ∑ i, ∑ j, if i ≠ j then
      (‖x i‖ ^ s + ‖x j‖ ^ s) / (2 * ‖x i - x j‖) else 0 := by
  rw [hpsPair_ordered]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split <;> ring

theorem hpsPair_unordered_half (s : ℝ) (x : Configuration N) :
    (∑ i, ∑ j, if i < j then (‖x i‖ ^ s + ‖x j‖ ^ s) / (2 * ‖x i - x j‖) else 0) =
      1/2 * hpsPair s x := by
  simp only [hpsPair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split <;> ring

theorem hpsPair_mul (s : ℝ) (x : Configuration N) (m : ℝ) :
    hpsPair s x * m = ∑ i, ∑ j, ‖x i‖ ^ s *
      (if i ≠ j then m / ‖x i - x j‖ else 0) := by
  let f (i j : Fin N) := ‖x i‖ ^ s * (if i ≠ j then m / ‖x i - x j‖ else 0)
  have h (i j : Fin N) :
      (if i ≠ j then (‖x i‖ ^ s + ‖x j‖ ^ s) / ‖x i - x j‖ else 0) * m =
        f i j + f j i := by
    by_cases hij : i = j
    · subst j; simp [f]
    · simp only [f, ite_eq_left hij, ite_eq_left (Ne.symm hij), norm_sub_rev (x j) (x i)]
      ring
  rw [hpsPair_ordered, mul_assoc]
  simp only [Finset.sum_mul, h, Finset.sum_add_distrib]
  rw [show (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j from Finset.sum_comm]
  change _ = ∑ i, ∑ j, f i j
  ring

def hpsBox (N k : ℕ) := Metric.closedBall (0 : Configuration N) (2 * truncationRadius k)

theorem mem_hpsBox (k : ℕ) (x : Configuration N) :
    x ∈ hpsBox N k ↔ ∀ i, ‖x i‖ ≤ 2 * truncationRadius k := by
  rw [hpsBox, Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (truncationRadius_pos k).le)]

theorem hpsBox_compact (N k : ℕ) : IsCompact (hpsBox N k) := isCompact_closedBall _ _

theorem hps_cut_integrable {k : ℕ} {f w : Configuration N → ℝ} (hf : Integrable f)
    (hs : ∀ᵐ x, x ∉ hpsBox N k → f x = 0) (hw : Continuous w) :
    Integrable (fun x => w x * f x) := by
  obtain ⟨C,hC⟩ := (hpsBox_compact N k).exists_bound_of_continuousOn hw.continuousOn
  apply (hf.norm.const_mul C).mono' (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards [hs] with x hx
  by_cases h : x ∈ hpsBox N k
  · rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC x h) (norm_nonneg _)
  · simp [hx h]

theorem hps_cut_zero (F : fermionGraph N) (k : ℕ) (σ : Spins N) :
    ∀ᵐ x, x ∉ hpsBox N k → graphComponent σ none (cutState F k) x = 0 :=
  (cut_support F k σ).mono fun x hx h => (hx (mt (mem_hpsBox k x).mpr h)).1

theorem hpsMoment_continuous {p : ℝ} (hp : 0 ≤ p) :
    Continuous (hpsMoment (N := N) p) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm.rpow_const (fun _ => Or.inr hp)

theorem hpsMoment_integrable {p : ℝ} (hp : 0 ≤ p) (F : fermionGraph N) (k : ℕ) (σ : Spins N) :
    Integrable (fun x => hpsMoment p x * ‖graphComponent σ none (cutState F k) x‖ ^ 2) :=
  hps_cut_integrable (k := k) (graph_sq_integrable _ _)
    ((hps_cut_zero F k σ).mono fun x hx h => by simp [hx h]) (hpsMoment_continuous hp)

theorem hps_coord_integrable {p : ℝ} (hp : 0 ≤ p) (F : fermionGraph N) (k : ℕ)
    (σ : Spins N) (i : Fin N) :
    Integrable (fun x => ‖x i‖ ^ p * ‖graphComponent σ none (cutState F k) x‖ ^ 2) :=
  hps_cut_integrable (k := k) (graph_sq_integrable _ _)
    ((hps_cut_zero F k σ).mono fun x hx h => by simp [hx h])
    ((continuous_apply i).norm.rpow_const (fun _ => Or.inr hp))

theorem hpsMomentAt_sum {p : ℝ} (hp : 0 ≤ p) (F : fermionGraph N) (k : ℕ) :
    hpsMomentAt p (cutState F k) =
      ∑ i, weightedMass (cutState F k) (fun x => ‖x i‖ ^ p) := by
  unfold hpsMomentAt weightedMass hpsMoment
  rw [Finset.sum_comm (f := fun i σ =>
    ∫ x, ‖x i‖ ^ p * ‖graphComponent σ none (cutState F k) x‖ ^ 2)]
  simp only [Finset.sum_mul, integral_finsetSum _ (fun i _ => hps_coord_integrable hp F k _ i)]

theorem hps_pair_density_integrable (F : fermionGraph N) (σ : Spins N) (i j : Fin N) :
    Integrable (fun x => if i ≠ j then ‖graphComponent σ none F x‖ ^ 2 / ‖x i - x j‖ else 0) := by
  by_cases h : i ≠ j
  · simpa only [ite_eq_left h] using graph_pair_integrable F σ i j h
  · simp only [ite_eq_right h]; exact integrable_zero _ _ _

theorem hps_pair_term_integrable {p : ℝ} (hp : 0 ≤ p) (F : fermionGraph N) (k : ℕ)
    (σ : Spins N) (i j : Fin N) :
    Integrable (fun x => ‖x i‖ ^ p *
      (if i ≠ j then ‖graphComponent σ none (cutState F k) x‖ ^ 2 / ‖x i - x j‖ else 0)) :=
  hps_cut_integrable (k := k) (hps_pair_density_integrable _ _ _ _)
    ((hps_cut_zero F k σ).mono fun x hx h => by simp [hx h])
    ((continuous_apply i).norm.rpow_const (fun _ => Or.inr hp))

theorem hpsPair_integrable {p : ℝ} (hp : 0 ≤ p) (F : fermionGraph N) (k : ℕ) (σ : Spins N) :
    Integrable (fun x => hpsPair p x * ‖graphComponent σ none (cutState F k) x‖ ^ 2) := by
  simp only [hpsPair_mul]
  exact integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => hps_pair_term_integrable hp F k σ i j

theorem hpsPairAt_sum {p : ℝ} (hp : 0 ≤ p) (F : fermionGraph N) (k : ℕ) :
    hpsPairAt p (cutState F k) =
      ∑ i, weightedPairs (cutState F k) i (fun x => ‖x i‖ ^ p) := by
  unfold hpsPairAt weightedMass weightedPairs
  simp only [hpsPair_mul]
  rw [Finset.sum_comm (f := fun i σ => ∑ j,
    ∫ x, ‖x i‖ ^ p * (if i ≠ j then ‖graphComponent σ none (cutState F k) x‖ ^ 2 /
      ‖x i - x j‖ else 0))]
  apply Finset.sum_congr rfl
  intro σ _
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    hps_pair_term_integrable hp F k σ i j]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ =>
    hps_pair_term_integrable hp F k σ i j

end
end AtomicIonization.Unconditional
