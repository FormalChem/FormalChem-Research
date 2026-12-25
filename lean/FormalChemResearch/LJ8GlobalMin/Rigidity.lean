module

public import FormalChemResearch.LJ8GlobalMin.Checker

/-!
# Rigidity interface and the gluing–uniqueness engine

This module contains the abstract gluing engine used by both the LJ8 and the LJ9
assembly theorems:

* `frobSq` / `frobNorm` on configurations;
* `centered` and the rigid-motion slice `rigidSlice`;
* the Fréchet stationarity predicate `StationaryF` and its equivalence with the
  directional `Stationary` predicate of `Model`;
* the strict-growth interface `StrictGrowth` (the output of the Krawczyk /
  sliced-Hessian certificate; the dense numeric verification of the certificate
  is the external rigidity layer);
* the gluing lemma `congruent_of_glued_below` and the completeness theorem
  `global_optimality_and_uniqueness_of_stationary_gluing`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open FormalChemResearch.Common

namespace FormalChemResearch.LJ8GlobalMin

/-- Squared Frobenius norm of a configuration. -/
def frobSq {N : ℕ} (X : Config 3 N) : ℝ := ∑ i, ∑ k, (X i k) ^ 2

/-- Frobenius norm of a configuration. -/
def frobNorm {N : ℕ} (X : Config 3 N) : ℝ := Real.sqrt (frobSq X)

theorem frobSq_nonneg {N : ℕ} (X : Config 3 N) : 0 ≤ frobSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobNorm_nonneg {N : ℕ} (X : Config 3 N) : 0 ≤ frobNorm X :=
  Real.sqrt_nonneg _

theorem frobNorm_eq_zero_iff {N : ℕ} (X : Config 3 N) : frobNorm X = 0 ↔ X = 0 := by
  constructor
  · intro h
    have hsq : frobSq X = 0 := by
      have := congrArg (· ^ 2) h
      simpa [frobNorm, Real.sq_sqrt (frobSq_nonneg X)] using this
    funext i k
    have h1 : (∑ k, (X i k) ^ 2) = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        Finset.sum_nonneg fun k _ => sq_nonneg (X i k))).mp hsq
      exact h i (Finset.mem_univ i)
    have h2 : (X i k) ^ 2 = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (X i k))).mp h1
      exact h k (Finset.mem_univ k)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  · intro h
    subst h
    simp [frobNorm, frobSq]

theorem frobNorm_pos_of_ne_zero {N : ℕ} {X : Config 3 N} (h : X ≠ 0) : 0 < frobNorm X := by
  have hne : frobNorm X ≠ 0 := fun h0 => h ((frobNorm_eq_zero_iff X).mp h0)
  exact lt_of_le_of_ne (frobNorm_nonneg X) (Ne.symm hne)

theorem fragNorm_sub_ne_zero {N : ℕ} {X Y : Config 3 N} (h : X ≠ Y) :
    0 < frobNorm (X - Y) :=
  frobNorm_pos_of_ne_zero (sub_ne_zero.mpr h)

/-- A configuration is centred when every coordinate has zero sum. -/
def centered {N : ℕ} (X : Config 3 N) : Prop := ∀ k, ∑ i, X i k = 0

/-- The linear slice orthogonal to rigid motions (translations and rotations). -/
def rigidSlice {N : ℕ} (Y D : Config 3 N) : Prop :=
  centered D ∧
    (∀ a b : Fin 3, ∑ i, (D i a * Y i b - D i b * Y i a) = 0)

/-- Fréchet stationarity: differentiable with vanishing derivative. -/
def StationaryF {N : ℕ} (E : Config 3 N → ℝ) (Y : Config 3 N) : Prop :=
  DifferentiableAt ℝ E Y ∧ fderiv ℝ E Y = 0

/-- The directional and Fréchet stationarity predicates agree on collision-free configurations. -/
theorem stationary_iff_stationaryF {N : ℕ} {X : Config 3 N} (hf : CollisionFree X) :
    Stationary N X ↔ StationaryF (energy N) X := by
  constructor
  · intro hs
    refine ⟨differentiableAt_energy X hf, ?_⟩
    apply ContinuousLinearMap.ext
    intro V
    have hline : HasDerivAt (fun t : ℝ => X + t • V) V 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • V) V 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const V
      simpa using h1.const_add X
    have hE := (differentiableAt_energy X hf).hasFDerivAt
    have hcomp := hE.comp_hasDerivAt_of_eq 0 hline (by simp)
    have huniq := hcomp.unique (hs V)
    simpa using huniq
  · rintro ⟨hdiff, hfderiv⟩ V
    have hline : HasDerivAt (fun t : ℝ => X + t • V) V 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • V) V 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const V
      simpa using h1.const_add X
    have hE := hdiff.hasFDerivAt
    have hcomp := hE.comp_hasDerivAt_of_eq 0 hline (by simp)
    have hzero : (fderiv ℝ (energy N) X) V = 0 := by rw [hfderiv]; rfl
    have hcomp' : HasDerivAt (fun t : ℝ => energy N (X + t • V))
        ((fderiv ℝ (energy N) X) V) 0 := hcomp
    exact hcomp'.congr_deriv hzero

/-- Strict growth on the rigid slice within a radius `R`: the numeric output of the
Krawczyk ball / sliced-Hessian certificate. -/
structure StrictGrowth {N : ℕ} (E : Config 3 N → ℝ) (Y : Config 3 N) (R : ℝ) : Prop where
  strict : ∀ Z : Config 3 N, rigidSlice Y (Z - Y) → frobNorm (Z - Y) ≤ R → Z ≠ Y →
    E Y < E Z

/-- Openness of the collision-free locus. -/
theorem isOpen_collisionFree {N : ℕ} : IsOpen {X : Config 3 N | CollisionFree X} := by
  simp only [CollisionFree, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (by
      simp only [sqDist, dotProduct]
      fun_prop)

/-- A minimiser of an arbitrary energy `E`. -/
def GlobalMinOf {N : ℕ} (E : Config 3 N → ℝ) (X : Config 3 N) : Prop :=
  CollisionFree X ∧ ∀ Y : Config 3 N, CollisionFree Y → E X ≤ E Y

theorem globalMinOf_energy_iff {N : ℕ} (X : Config 3 N) :
    GlobalMinOf (energy N) X ↔ GlobalMinimizer N X := Iff.rfl

/-- Congruence invariance of the energy yields invariance of global minimality. -/
theorem congruent_globalMinOf {N : ℕ} {E : Config 3 N → ℝ} {X Y : Config 3 N}
    (hXY : congruent X Y) (hE : E X = E Y) :
    GlobalMinOf E X ↔ GlobalMinOf E Y := by
  have hfree := collisionFree_congruent hXY
  constructor
  · rintro ⟨hf, hmin⟩
    refine ⟨hfree.mp hf, fun Z hZ => ?_⟩
    rw [← hE]
    exact hmin Z hZ
  · rintro ⟨hf, hmin⟩
    refine ⟨hfree.mpr hf, fun Z hZ => ?_⟩
    rw [hE]
    exact hmin Z hZ

/-- A minimiser of a differentiable energy is Fréchet stationary. -/
theorem globalMinOf_stationary {N : ℕ} {E : Config 3 N → ℝ} {X : Config 3 N}
    (hmin : GlobalMinOf E X) (hdiff : DifferentiableAt ℝ E X) : StationaryF E X := by
  have hminOn : IsMinOn E {Z : Config 3 N | CollisionFree Z} X := isMinOn_iff.mpr hmin.2
  exact ⟨hdiff, (hminOn.isLocalMin (isOpen_collisionFree.mem_nhds hmin.1)).fderiv_eq_zero⟩

/-- A configuration glued below a strict-growth witness must already be congruent to `Y`. -/
theorem congruent_of_glued_below {N : ℕ} {E : Config 3 N → ℝ} {Y X : Config 3 N} {R : ℝ}
    (hstrict : StrictGrowth E Y R) (hinv : ∀ A B, congruent A B → E A = E B)
    (hE : E X ≤ E Y)
    (hglue : ∃ Z, congruent X Z ∧ rigidSlice Y (Z - Y) ∧ frobNorm (Z - Y) ≤ R) :
    congruent X Y := by
  obtain ⟨Z, hXZ, hs, hr⟩ := hglue
  have hZY : Z = Y := by
    by_contra hne
    have hp : 0 < frobNorm (Z - Y) := fragNorm_sub_ne_zero hne
    have hgrow := hstrict.strict Z hs hr hne
    rw [← hinv X Z hXZ] at hgrow
    exact (not_lt_of_ge hE) hgrow
  exact hZY ▸ hXZ

/-- Completeness and gluing on the collision-free sublevel set establish attainment
and uniqueness of the minimiser, for an arbitrary differentiable energy `E`. -/
theorem global_optimality_and_uniqueness_of_stationary_gluing {N : ℕ} {α : Type*}
    {E : Config 3 N → ℝ} {Y : Config 3 N} {U R : ℝ}
    (hstrict : StrictGrowth E Y R) (_hYstat : StationaryF E Y)
    (hYfree : CollisionFree Y) (hinv : ∀ A B, congruent A B → E A = E B)
    (hU : E Y ≤ U) (hdiff : ∀ X, CollisionFree X → E X ≤ U → DifferentiableAt ℝ E X)
    (weakGraph : Config 3 N → α) (candidate : α) (excluded : Set α)
    (hpartition : ∀ X, CollisionFree X → E X ≤ U →
      weakGraph X ∈ excluded ∨ weakGraph X = candidate)
    (hexclude : ∀ X, CollisionFree X → StationaryF E X → E X ≤ U →
      weakGraph X ∈ excluded → False)
    (hattains : ∃ X, GlobalMinOf E X)
    (hglue : ∀ X, CollisionFree X → E X ≤ U → weakGraph X = candidate →
      StationaryF E X →
      ∃ Z, congruent X Z ∧ rigidSlice Y (Z - Y) ∧ frobNorm (Z - Y) ≤ R) :
    GlobalMinOf E Y ∧ ∀ X, GlobalMinOf E X ↔ congruent X Y := by
  have hsame (X : Config 3 N) (hX : GlobalMinOf E X) : congruent X Y := by
    have hXle := hX.2 Y hYfree
    have hsub := hXle.trans hU
    have hstatX : StationaryF E X := globalMinOf_stationary hX (hdiff X hX.1 hsub)
    have hgraph := (hpartition X hX.1 hsub).resolve_left (hexclude X hX.1 hstatX hsub)
    exact congruent_of_glued_below hstrict hinv hXle (hglue X hX.1 hsub hgraph hstatX)
  obtain ⟨X₀, hX₀⟩ := hattains
  have hmin := (congruent_globalMinOf (hsame X₀ hX₀) (hinv X₀ Y (hsame X₀ hX₀))).mp hX₀
  exact ⟨hmin, fun X => ⟨hsame X,
    fun hXY => (congruent_globalMinOf hXY (hinv X Y hXY)).mpr hmin⟩⟩

end FormalChemResearch.LJ8GlobalMin
