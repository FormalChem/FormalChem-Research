module

public import FormalChemResearch.Common.Potentials
public import FormalChemResearch.Common.Geometry
public import FormalChemResearch.Common.Certificate
public import FormalChemResearch.Common.Replay
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# The v4 3D Lennard–Jones model for the LJ8 / LJ9 monograph

This module introduces the three-dimensional Lennard–Jones energy on the shared
`FormalChemResearch.Common` configuration type, together with the notions of
collision-freeness, stationarity, congruence and global minimality.

The pair potential is the unit-equilibrium convention `Common.ljPaper`
(`V(q) = q⁻¹ ^ 6 - 2 q⁻¹ ^ 3` on squared distances), matching the study's
`ljPaper` convention.  All geometric invariance statements are inherited from
`FormalChemResearch.Common.Geometry`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Matrix
open FormalChemResearch.Common

namespace FormalChemResearch.LJ8GlobalMin

/-! ### Pair indexing and the energy -/

/-- Unordered particle pairs `{i, j}` with `i < j`. -/
def unorderedPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- The exact paper Lennard–Jones energy on the v4 configuration type. -/
def energy (N : ℕ) (X : Config 3 N) : ℝ := pairSum ljPaper.energy X

theorem sqDist_comm {N : ℕ} (X : Config 3 N) (i j : Fin N) :
    sqDist X i j = sqDist X j i := by
  simp only [sqDist, dotProduct, Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem sqDist_self {N : ℕ} (X : Config 3 N) (i : Fin N) : sqDist X i i = 0 := by
  simp [sqDist, dotProduct]

private theorem two_mul_sum_unordered {N : ℕ} {F : Fin N → Fin N → ℝ}
    (hsymm : ∀ i j, F i j = F j i) (hdiag : ∀ i, F i i = 0) :
    2 * (∑ p ∈ unorderedPairs N, F p.1 p.2) = ∑ i, ∑ j, F i j := by
  classical
  rw [unorderedPairs, Finset.sum_filter, ← Fintype.sum_prod_type' F]
  let lower (p : Fin N × Fin N) := if p.1 < p.2 then F p.1 p.2 else 0
  have hpoint (p : Fin N × Fin N) : F p.1 p.2 = lower p + lower p.swap := by
    obtain ⟨i, j⟩ := p
    rcases lt_trichotomy i j with h | rfl | h
    · simp [lower, h, not_lt_of_gt h]
    · simp [lower, hdiag]
    · simp [lower, h, not_lt_of_gt h, hsymm j i]
  change 2 * (∑ p, lower p) = _
  rw [show (∑ p : Fin N × Fin N, F p.1 p.2) = ∑ p, (lower p + lower p.swap) from
    Finset.sum_congr rfl fun p _ => hpoint p]
  rw [Finset.sum_add_distrib, show (∑ p : Fin N × Fin N, lower p.swap) = ∑ p, lower p from
    Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N)) lower]
  ring

/-- The energy as a sum over unordered pairs. -/
theorem energy_eq_sum_unordered (N : ℕ) (X : Config 3 N) :
    energy N X = ∑ p ∈ unorderedPairs N, ljPaper.energy (sqDist X p.1 p.2) := by
  have h := two_mul_sum_unordered
    (F := fun i j => if i = j then (0 : ℝ) else ljPaper.energy (sqDist X i j))
    (fun i j => by
      by_cases hij : i = j
      · subst j; rfl
      · simp [hij, Ne.symm hij, sqDist_comm X i j])
    (fun i => by simp)
  unfold energy pairSum
  rw [← h]
  have hset : ∑ p ∈ unorderedPairs N,
      (if p.1 = p.2 then (0 : ℝ) else ljPaper.energy (sqDist X p.1 p.2)) =
      ∑ p ∈ unorderedPairs N, ljPaper.energy (sqDist X p.1 p.2) := by
    apply Finset.sum_congr rfl
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.ne
    simp [hne]
  rw [hset]
  ring

theorem collisionFree_iff_pair_positive {N : ℕ} (X : Config 3 N) :
    CollisionFree X ↔ ∀ p ∈ unorderedPairs N, 0 < sqDist X p.1 p.2 := by
  constructor
  · intro h p hp
    exact h p.1 p.2 (ne_of_lt (Finset.mem_filter.mp hp).2)
  · intro h i j hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact h (i, j) (by simp [unorderedPairs, hij])
    · rw [sqDist_comm X i j]
      exact h (j, i) (by simp [unorderedPairs, hji])

/-- Pairs with both endpoints in `S`. -/
def inducedPairs {N : ℕ} (S : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  (unorderedPairs N).filter fun p => p.1 ∈ S ∧ p.2 ∈ S

/-- Pairs with at least one endpoint outside `S`. -/
def incidentPairs {N : ℕ} (S : Finset (Fin N)) : Finset (Fin N × Fin N) :=
  (unorderedPairs N).filter fun p => ¬ (p.1 ∈ S ∧ p.2 ∈ S)

/-- Energy of the induced sub-configuration on `S`. -/
def inducedEnergy {N : ℕ} (X : Config 3 N) (S : Finset (Fin N)) : ℝ :=
  ∑ p ∈ inducedPairs S, ljPaper.energy (sqDist X p.1 p.2)

/-- Vertex-deletion splitting of the energy. -/
theorem vertex_deletion_sound {N : ℕ} (X : Config 3 N) (S : Finset (Fin N)) :
    energy N X = inducedEnergy X S +
      (∑ p ∈ incidentPairs S, ljPaper.energy (sqDist X p.1 p.2)) := by
  rw [energy_eq_sum_unordered]
  exact (Finset.sum_filter_add_sum_filter_not (unorderedPairs N)
    (fun p => p.1 ∈ S ∧ p.2 ∈ S) (fun p => ljPaper.energy (sqDist X p.1 p.2))).symm

/-! ### Symmetries -/

theorem energy_permute {N : ℕ} (X : Config 3 N) (σ : Equiv.Perm (Fin N)) :
    energy N (permute X σ) = energy N X :=
  pairSum_permute ljPaper.energy X σ

theorem energy_rigid {N : ℕ} (X : Config 3 N) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q ∈ orthogonalGroup (Fin 3) ℝ) (a : Fin 3 → ℝ) :
    energy N (rigid X Q a) = energy N X :=
  pairSum_rigid ljPaper.energy X Q a hQ

theorem collisionFree_permute_iff {N : ℕ} (X : Config 3 N) (σ : Equiv.Perm (Fin N)) :
    CollisionFree (permute X σ) ↔ CollisionFree X :=
  collisionFree_permute X σ

theorem collisionFree_rigid_iff {N : ℕ} (X : Config 3 N) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (a : Fin 3 → ℝ) (hQ : Q ∈ orthogonalGroup (Fin 3) ℝ) :
    CollisionFree (rigid X Q a) ↔ CollisionFree X :=
  collisionFree_rigid X Q a hQ

/-! ### Congruence and global minimisers -/

/-- Two configurations are congruent if one is obtained from the other by a particle
relabelling followed by a Euclidean isometry (reflections included). -/
def congruent {N : ℕ} (X Y : Config 3 N) : Prop :=
  ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (_ : Q ∈ orthogonalGroup (Fin 3) ℝ)
    (a : Fin 3 → ℝ) (σ : Equiv.Perm (Fin N)),
    Y = rigid (permute X σ) Q a

theorem congruent_refl {N : ℕ} (X : Config 3 N) : congruent X X :=
  ⟨1, one_mem _, 0, Equiv.refl _, by
    funext i k
    simp [rigid, permute]⟩

theorem collisionFree_congruent {N : ℕ} {X Y : Config 3 N} (h : congruent X Y) :
    CollisionFree X ↔ CollisionFree Y := by
  rcases h with ⟨Q, hQ, a, σ, rfl⟩
  rw [collisionFree_rigid_iff _ Q a hQ, collisionFree_permute_iff]

theorem energy_congruent {N : ℕ} {X Y : Config 3 N} (h : congruent X Y) :
    energy N X = energy N Y := by
  rcases h with ⟨Q, hQ, a, σ, rfl⟩
  rw [energy_rigid _ Q hQ a, energy_permute]

/-- A collision-free global minimiser of the `N`-particle energy. -/
def GlobalMinimizer (N : ℕ) (X : Config 3 N) : Prop :=
  CollisionFree X ∧ ∀ Y : Config 3 N, CollisionFree Y → energy N X ≤ energy N Y

/-! ### Stationarity -/

/-- Stationarity in the sense of vanishing directional derivatives along all lines. -/
def Stationary (N : ℕ) (X : Config 3 N) : Prop :=
  ∀ V : Config 3 N, HasDerivAt (fun t : ℝ => energy N (X + t • V)) 0 0

theorem Stationary.relabel {N : ℕ} {X : Config 3 N} (hs : Stationary N X)
    (σ : Equiv.Perm (Fin N)) : Stationary N (permute X σ) := by
  intro V
  have h (t : ℝ) : energy N (permute X σ + t • V) =
      energy N (X + t • (permute V σ.symm)) := by
    have hcoord : permute X σ + t • V = permute (X + t • permute V σ.symm) σ := by
      funext i a
      simp [permute]
    rw [hcoord, energy_permute]
  simp_rw [h]
  exact hs _

/-! ### Smoothness of the energy -/

/-- The squared-distance function is differentiable in the configuration. -/
theorem differentiableAt_sqDist {N : ℕ} (X : Config 3 N) (i j : Fin N) :
    DifferentiableAt ℝ (fun Z : Config 3 N => sqDist Z i j) X := by
  simp only [sqDist, dotProduct]
  fun_prop

/-- The paper pair potential is differentiable at every positive argument. -/
theorem differentiableAt_ljPaper {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ ljPaper.energy s :=
  PairSpec.differentiable ljPaper hs

theorem energy_eq_filtered (N : ℕ) (X : Config 3 N) :
    energy N X = ∑ p ∈ unorderedPairs N, ljPaper.energy (sqDist X p.1 p.2) :=
  energy_eq_sum_unordered N X

theorem differentiableAt_energy {N : ℕ} (X : Config 3 N) (hf : CollisionFree X) :
    DifferentiableAt ℝ (energy N) X := by
  rw [show energy N = fun Z => ∑ p ∈ unorderedPairs N,
      ljPaper.energy (sqDist Z p.1 p.2) from funext fun Z => energy_eq_sum_unordered N Z]
  refine DifferentiableAt.fun_sum fun p hp => ?_
  have hpos : 0 < sqDist X p.1 p.2 := hf p.1 p.2 (ne_of_lt (Finset.mem_filter.mp hp).2)
  exact (differentiableAt_ljPaper hpos).comp X (differentiableAt_sqDist X p.1 p.2)

/-- A global minimiser is stationary. -/
theorem stationary_of_globalMinimizer {N : ℕ} {X : Config 3 N}
    (hm : GlobalMinimizer N X) : Stationary N X := by
  intro V
  have ho : IsOpen {Y : Config 3 N | CollisionFree Y} := by
    simp only [CollisionFree, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (by
        simp only [sqDist, dotProduct]
        fun_prop)
  have hl : IsLocalMin (fun t : ℝ => energy N (X + t • V)) 0 := by
    have hc : Continuous (fun t : ℝ => X + t • V) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (ho.mem_nhds (x := X + (0 : ℝ) • V) (by simpa using hm.1))] with t ht
    change energy N (X + (0 : ℝ) • V) ≤ energy N (X + t • V)
    simpa using hm.2 _ ht
  have hd : DifferentiableAt ℝ (fun t : ℝ => energy N (X + t • V)) 0 := by
    have hX : X + (0 : ℝ) • V = X := by simp
    have hE : DifferentiableAt ℝ (energy N) (X + (0 : ℝ) • V) := by
      rw [hX]; exact differentiableAt_energy X hm.1
    have hpath : DifferentiableAt ℝ (fun t : ℝ => X + t • V) 0 := by fun_prop
    exact hE.comp 0 hpath
  have h := hd.hasDerivAt
  have hzero : deriv (fun t : ℝ => energy N (X + t • V)) 0 = 0 :=
    IsLocalMin.deriv_eq_zero hl
  rw [hzero] at h
  exact h

end FormalChemResearch.LJ8GlobalMin
