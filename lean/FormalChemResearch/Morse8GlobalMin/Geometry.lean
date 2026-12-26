module

public import FormalChemResearch.Morse8GlobalMin.Potential
public import Chemlib.Structure.AutomorphismActions

@[expose] public section
noncomputable section
namespace FormalChemResearch.Morse8GlobalMin

open FormalChemResearch.Common
open Matrix

/-- Relabel particles by a permutation. -/
def relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (X : ConfigN n) : ConfigN n :=
  Common.permute X σ

theorem energyN_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (X : ConfigN n) :
    energyN (relabel σ X) = energyN X :=
  pairSum_permute morse3.energy X σ

theorem energy_relabel (σ : Equiv.Perm (Fin 8)) (X : Config) :
    energy (relabel σ X) = energy X :=
  pairSum_permute morse3.energy X σ

theorem energy_rigid (Q : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3 → ℝ)
    (hQ : Q ∈ orthogonalGroup (Fin 3) ℝ) (X : Config) :
    energy (Common.rigid X Q a) = energy X :=
  pairSum_rigid morse3.energy X Q a hQ

theorem energy_translation (a : Fin 3 → ℝ) (X : Config) :
    energy (Common.rigid X 1 a) = energy X :=
  energy_rigid 1 a (one_mem _) X

theorem energy_O3 (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q ∈ orthogonalGroup (Fin 3) ℝ)
    (X : Config) : energy (Common.rigid X Q 0) = energy X := by
  simpa using energy_rigid Q 0 hQ X

/-! ### Unordered pairs, graph masks and relabeling -/

abbrev EdgePair (N : ℕ) := Fin N × Fin N

/-- The lexicographic index of an ordered pair `i < j` among all `N.choose 2` pairs. -/
def edgeIndex {N : ℕ} (e : EdgePair N) : ℕ :=
  e.1.val * (2 * N - 1 - e.1.val) / 2 + e.2.val - e.1.val - 1

def indexedGraph (N mask : ℕ) : Finset (EdgePair N) :=
  (unorderedPairs N).filter fun e => mask.testBit (edgeIndex e)

abbrev Graph := Finset (EdgePair 8)

def graph (mask : ℕ) : Graph := indexedGraph 8 mask

def rename {N : ℕ} (p : Fin N → Fin N) (e : EdgePair N) : EdgePair N :=
  (min (p e.1) (p e.2), max (p e.1) (p e.2))

theorem rename_comp {N : ℕ} (p q : Fin N → Fin N) (e : EdgePair N) :
    rename q (rename p e) = rename (q ∘ p) e := by
  unfold rename
  rcases le_total (p e.1) (p e.2) with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, min_comm, max_comm]

theorem rename_mem {N : ℕ} (p : Equiv.Perm (Fin N)) {e : EdgePair N}
    (he : e ∈ unorderedPairs N) : rename p e ∈ unorderedPairs N := by
  have hn := p.injective.ne (ne_of_lt (Finset.mem_filter.mp he).2)
  simp only [unorderedPairs, Finset.mem_filter, Finset.mem_univ, true_and, rename]
  rcases lt_or_gt_of_ne hn with h | h
  · simpa [min_eq_left h.le, max_eq_right h.le] using h
  · simpa [min_eq_right h.le, max_eq_left h.le] using h

theorem restore {N : ℕ} (p : Equiv.Perm (Fin N)) {e : EdgePair N}
    (he : e ∈ unorderedPairs N) : rename p.symm (rename p e) = e := by
  have h := (Finset.mem_filter.mp he).2.le
  rw [rename_comp]
  simp [rename, min_eq_left h, max_eq_right h]

theorem rename_injective {N : ℕ} (p : Equiv.Perm (Fin N)) {e f : EdgePair N}
    (he : e ∈ unorderedPairs N) (hf : f ∈ unorderedPairs N)
    (h : rename p e = rename p f) : e = f := by
  rw [← restore p he, ← restore p hf, h]

/-! ### Weak pairs, retained energy and deletion -/

def pairEnergy {n : ℕ} (X : ConfigN n) (p : Fin n × Fin n) : ℝ :=
  morsePair (morseDistance X p.1 p.2)

theorem pairEnergy_symm {n : ℕ} (X : ConfigN n) (i j : Fin n) :
    pairEnergy X (i, j) = pairEnergy X (j, i) :=
  congrArg morsePair (morseDistance_symm X i j)

def weakPairs {n : ℕ} (X : ConfigN n) (τ : ℝ) : Finset (Fin n × Fin n) :=
  (unorderedPairs n).filter fun p => -τ ≤ pairEnergy X p

/-- Weak pairs of the octamer at the paper threshold `τ = 3/10`. -/
def weak (X : Config) : Finset (Fin 8 × Fin 8) := weakPairs X (3 / 10)

theorem weak_mem_iff (X : Config) (p : Fin 8 × Fin 8) :
    p ∈ weak X ↔ p.1 < p.2 ∧ -(3 / 10 : ℝ) ≤ pairEnergy X p := by
  simp [weak, weakPairs, unorderedPairs]

def retainedPairs {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (unorderedPairs n).filter fun p => p.1 ∉ S ∧ p.2 ∉ S

def incidentPairs {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (unorderedPairs n).filter fun p => ¬ (p.1 ∉ S ∧ p.2 ∉ S)

def retainedEnergy {n : ℕ} (X : ConfigN n) (S : Finset (Fin n)) : ℝ :=
  ∑ p ∈ retainedPairs S, pairEnergy X p

theorem unorderedPairs_card (N : ℕ) : (unorderedPairs N).card = N.choose 2 := by
  simpa only [unorderedPairs, Finset.univ_product_univ, Finset.card_univ, Fintype.card_fin] using
    Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin N)))

theorem unorderedPairs_card_eight : (unorderedPairs 8).card = 28 := by
  rw [unorderedPairs_card]; decide

theorem retainedPairs_card {n : ℕ} (S : Finset (Fin n)) :
    (retainedPairs S).card = (n - S.card).choose 2 := by
  classical
  have h : retainedPairs S = (Sᶜ ×ˢ Sᶜ).filter fun p => p.1 < p.2 := by
    ext p
    simp [retainedPairs, unorderedPairs, and_comm]
  rw [h, Finset.card_product_filter_lt]
  simp [Finset.card_compl]

theorem incidentPairs_card {n : ℕ} (S : Finset (Fin n)) :
    (incidentPairs S).card = n.choose 2 - (n - S.card).choose 2 := by
  have h : (retainedPairs S).card + (incidentPairs S).card = (unorderedPairs n).card :=
    Finset.card_filter_add_card_filter_not (s := unorderedPairs n)
      (p := fun p => p.1 ∉ S ∧ p.2 ∉ S)
  rw [retainedPairs_card, unorderedPairs_card] at h
  omega

theorem retained_energy_split {n : ℕ} (X : ConfigN n) (S : Finset (Fin n)) :
    retainedEnergy X S + ∑ p ∈ incidentPairs S, pairEnergy X p = energyN X := by
  rw [energyN_eq_sum]
  unfold retainedEnergy retainedPairs incidentPairs
  exact Finset.sum_filter_add_sum_filter_not (unorderedPairs n)
    (fun p => p.1 ∉ S ∧ p.2 ∉ S) (pairEnergy X)

theorem energyN_ge_sum_weak {n : ℕ} (X : ConfigN n) :
    -((unorderedPairs n).card : ℝ) ≤ energyN X := by
  rw [energyN_eq_sum]
  have h := Finset.sum_le_sum (s := unorderedPairs n) (f := fun _ => (-1 : ℝ))
    (g := fun p => morsePair (morseDistance X p.1 p.2))
    (fun p _ => morsePair_ge_neg_one _)
  simpa using h

theorem energy_ge_neg_28 (X : Config) : -28 ≤ energy X := by
  have h := energyN_ge_sum_weak X
  rw [unorderedPairs_card_eight] at h
  simpa [energy, energyN] using h

/-- A graph automorphism preserves the weak-pair graph under relabeling. -/
def weakSimpleGraph (X : Config) : SimpleGraph (Fin 8) where
  Adj i j := i ≠ j ∧ -(3 / 10 : ℝ) ≤ morsePair (morseDistance X i j)
  symm := ⟨fun i j h => ⟨h.1.symm, by
    rw [morseDistance_symm X j i]
    exact h.2⟩⟩
  loopless := ⟨fun i h => h.1 rfl⟩

theorem weakSimpleGraph_adj_relabel (σ : Equiv.Perm (Fin 8)) (X : Config) (i j : Fin 8) :
    (weakSimpleGraph (relabel σ X)).Adj i j ↔ (weakSimpleGraph X).Adj (σ i) (σ j) := by
  simp only [weakSimpleGraph, relabel, Common.permute]
  have hsq : sqDist (X ∘ σ) i j = sqDist X (σ i) (σ j) := rfl
  have hd : morseDistance (X ∘ σ) i j = morseDistance X (σ i) (σ j) := by
    simp only [morseDistance, hsq]
  simp only [hd]
  constructor
  · rintro ⟨hne, hw⟩
    exact ⟨fun heq => hne (σ.injective heq), hw⟩
  · rintro ⟨hne, hw⟩
    exact ⟨fun heq => hne (congrArg σ heq), hw⟩

/-! ### Euclidean Gram geometry -/

theorem isOpen_collisionFree : IsOpen {X : ConfigN 8 | CollisionFree X} := by
  let s (i : Fin 8) (j : {j : Fin 8 // i ≠ j}) : Set (ConfigN 8) := {X | 0 < sqDist X i j.1}
  have hset : {X : ConfigN 8 | CollisionFree X} = ⋂ i, ⋂ j, s i j :=
    Set.ext fun _ => ⟨fun h => Set.mem_iInter₂.mpr (fun i j => h i j.1 j.2),
      fun h i j hij => Set.mem_iInter₂.mp h i ⟨j, hij⟩⟩
  rw [hset]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  change IsOpen {X : ConfigN 8 | 0 < sqDist X i j.1}
  refine isOpen_lt continuous_const ?_
  unfold sqDist dotProduct
  apply continuous_finsetSum
  intro k _
  have h : Continuous fun X : ConfigN 8 => (X i - X j.1) k :=
    (continuous_apply_apply i k).sub (continuous_apply_apply j.1 k)
  exact h.mul h

def centered {d N : ℕ} (X : Common.Config d N) : Prop :=
  ∀ a, ∑ i, X i a = 0

def gram {d N : ℕ} (X : Common.Config d N) : Matrix (Fin N) (Fin N) ℝ :=
  let Xm : Matrix (Fin N) (Fin d) ℝ := X
  Xm * Xmᵀ

def quadratic {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ :=
  v ⬝ᵥ (A *ᵥ v)

def gramLower {ι : Type*} [Fintype ι] (lam : ℝ) (A : Matrix ι ι ℝ) : Prop :=
  ∀ v : ι → ℝ, lam * (v ⬝ᵥ v) ≤ quadratic A v

def frobSq {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : ℝ :=
  ∑ i, ∑ j, A i j ^ 2

def directionalHessian {d N : ℕ} (f : Common.Config d N → ℝ)
    (Z D : Common.Config d N) : ℝ :=
  iteratedFDeriv ℝ 2 f Z (fun _ => D)

def distanceError {d N : ℕ} (X Y : Common.Config d N) : ℝ :=
  ∑ p ∈ unorderedPairs N, (sqDist X p.1 p.2 - sqDist Y p.1 p.2) ^ 2

def frobNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) : ℝ := Real.sqrt (frobSq A)

theorem isGraphAutomorphism_iff (X : Config) (σ : Equiv.Perm (Fin 8)) :
    Chemlib.Structure.AutomorphismActions.IsGraphAutomorphism (weakSimpleGraph X) σ ↔
      ∀ i j, (weakSimpleGraph X).Adj (σ i) (σ j) ↔ (weakSimpleGraph X).Adj i j := Iff.rfl

end FormalChemResearch.Morse8GlobalMin
