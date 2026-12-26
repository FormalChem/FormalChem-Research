module

public import FormalChemResearch.Common.Main
public import FormalChemResearch.LJ2DCrystallization.FiniteClusters.LJ2DSeparationAndWitness
public import FormalChemResearch.LJ2DCrystallization.Crystallization.LJBochnerKernel

@[expose] public section

noncomputable section

open FormalChemResearch.Common Matrix

namespace FormalChemResearch.LJ2DCrystallization

variable {d N : ℕ}

/-!
# Shared two-dimensional Lennard-Jones interface

The three parts of the monograph are unified on the single squared-distance
potential `FormalChemResearch.Common.ljPaper` and the pair sum
`FormalChemResearch.Common.pairSum`.  The bridges below relate that shared
stack to the squared-distance convention of Part I and the distance convention
of Part III.
-/

/-- The Part I squared-distance potential agrees with `Common.ljPaper`. -/
theorem ljPaper_energy_eq_ljPair :
    ljPaper.energy = LJ2DSeparationAndWitness.ljPair := by
  funext s
  exact ljPaper_energy s

/-- The Part III distance potential is `Common.ljPaper` evaluated at the
squared distance. -/
theorem ljPotential_eq_ljPaper (r : ℝ) :
    LJBochnerKernel.ljPotential r = ljPaper.energy (r ^ 2) := by
  rw [ljPaper_energy]
  unfold LJBochnerKernel.ljPotential
  rw [inv_pow, inv_pow]
  ring_nf

/-- Common and Part I squared distances coincide. -/
theorem common_sqDist_eq (X : Config d N) (i j : Fin N) :
    FormalChemResearch.Common.sqDist X i j = GeneralSoundnessKernel.sqDist X i j := by
  simp only [FormalChemResearch.Common.sqDist, GeneralSoundnessKernel.sqDist, dotProduct,
    Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Squared distances are symmetric. -/
theorem common_sqDist_comm (X : Config d N) (i j : Fin N) :
    FormalChemResearch.Common.sqDist X i j = FormalChemResearch.Common.sqDist X j i := by
  simp only [FormalChemResearch.Common.sqDist, dotProduct, Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro k _
  ring

set_option maxHeartbeats 2000000 in
/-- The shared pair sum is the sum over unordered pairs used by Part I. -/
theorem pairSum_eq_sum_unorderedPairs (V : ℝ → ℝ) (X : Config d N) :
    pairSum V X = ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2),
      V (FormalChemResearch.Common.sqDist X p.1 p.2) := by
  let F : Fin N → Fin N → ℝ := fun i j => V (FormalChemResearch.Common.sqDist X i j)
  have hsym : ∀ i j, F i j = F j i := by
    intro i j
    simp only [F, common_sqDist_comm]
  have hdiag : (∑ i, ∑ j, if i = j then (0 : ℝ) else F i j) =
      ∑ p : Fin N × Fin N, if p.1 ≠ p.2 then F p.1 p.2 else 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  have hsplit : ∀ p : Fin N × Fin N,
      (if p.1 ≠ p.2 then F p.1 p.2 else 0) =
        (if p.1 < p.2 then F p.1 p.2 else 0) +
          (if p.2 < p.1 then F p.1 p.2 else 0) := by
    intro p
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · have hne : p.1 ≠ p.2 := h.ne
      simp [hne, h, not_lt.mpr h.le]
    · simp [h]
    · have hne : p.1 ≠ p.2 := h.ne'
      simp [hne, not_lt.mpr h.le, h]
  have hswap : (∑ p : Fin N × Fin N, if p.2 < p.1 then F p.1 p.2 else 0) =
      ∑ p : Fin N × Fin N, if p.1 < p.2 then F p.1 p.2 else 0 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i < j
    · simp [h, hsym j i]
    · simp [h]
  have hsum : (∑ p : Fin N × Fin N, (if p.1 ≠ p.2 then F p.1 p.2 else 0)) =
      2 * ∑ p : Fin N × Fin N, if p.1 < p.2 then F p.1 p.2 else 0 := by
    calc
      (∑ p : Fin N × Fin N, (if p.1 ≠ p.2 then F p.1 p.2 else 0))
          = ∑ p : Fin N × Fin N,
              ((if p.1 < p.2 then F p.1 p.2 else 0) +
                (if p.2 < p.1 then F p.1 p.2 else 0)) := by
            apply Finset.sum_congr rfl
            intro p _
            exact hsplit p
      _ = (∑ p : Fin N × Fin N, if p.1 < p.2 then F p.1 p.2 else 0) +
            (∑ p : Fin N × Fin N, if p.2 < p.1 then F p.1 p.2 else 0) :=
            Finset.sum_add_distrib
      _ = 2 * ∑ p : Fin N × Fin N, if p.1 < p.2 then F p.1 p.2 else 0 := by
            rw [hswap]; ring
  have hfilter : (∑ p : Fin N × Fin N, if p.1 < p.2 then F p.1 p.2 else 0) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2), F p.1 p.2 := by
    rw [Finset.sum_filter]
  unfold pairSum
  rw [hdiag, hsum, hfilter]
  ring

/-- The shared `Common.pairSum` with `ljPaper` is the Part I energy. -/
theorem pairSum_eq_ljEnergy (X : Config 2 N) :
    pairSum ljPaper.energy X = LJ2DSeparationAndWitness.ljEnergy 2 N X := by
  rw [pairSum_eq_sum_unorderedPairs (V := ljPaper.energy) (X := X), ljPaper_energy_eq_ljPair]
  unfold LJ2DSeparationAndWitness.ljEnergy GeneralSoundnessKernel.unorderedPairs
  apply Finset.sum_congr rfl
  intro p _
  rw [common_sqDist_eq]

/-- The coordinate representation of a Part III planar configuration. -/
def ofPoint2 {N : ℕ} (X : Fin N → LJBochnerKernel.Point2) : Config 2 N :=
  fun i => WithLp.ofLp (X i)

/-- The Part III planar representation of a coordinate configuration. -/
def toPoint2 {N : ℕ} (X : Config 2 N) : Fin N → LJBochnerKernel.Point2 :=
  fun i => WithLp.toLp 2 (X i)

/-- Euclidean squared distance agrees with the shared squared distance. -/
theorem norm_sub_sq_eq_sqDist {N : ℕ} (X : Fin N → LJBochnerKernel.Point2) (i j : Fin N) :
    ‖X i - X j‖ ^ 2 = FormalChemResearch.Common.sqDist (ofPoint2 X) i j := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [FormalChemResearch.Common.sqDist, dotProduct, Pi.sub_apply, ofPoint2,
    WithLp.ofLp_sub]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The Part III energy equals the shared `Common.pairSum` energy. -/
theorem ljEnergy_eq_pairSum {N : ℕ} (X : Fin N → LJBochnerKernel.Point2) :
    LJBochnerKernel.ljEnergy X = pairSum ljPaper.energy (ofPoint2 X) := by
  rw [pairSum_eq_sum_unorderedPairs (V := ljPaper.energy) (X := ofPoint2 X)]
  unfold LJBochnerKernel.ljEnergy LJBochnerKernel.unorderedPairs
  apply Finset.sum_congr rfl
  intro p _
  rw [← norm_sub_sq_eq_sqDist, ← ljPotential_eq_ljPaper]

/-! ### Two-dimensional Euclidean and permutation invariance -/

/-- Rigid-motion invariance of the Part I energy in the shared stack. -/
theorem ljEnergy_rigid (X : Config 2 N) (Q : Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → ℝ)
    (hQ : Q ∈ orthogonalGroup (Fin 2) ℝ) :
    LJ2DSeparationAndWitness.ljEnergy 2 N (FormalChemResearch.Common.rigid X Q a) =
      LJ2DSeparationAndWitness.ljEnergy 2 N X := by
  rw [← pairSum_eq_ljEnergy, ← pairSum_eq_ljEnergy]
  exact pairSum_rigid ljPaper.energy X Q a hQ

/-- Relabeling invariance of the Part I energy in the shared stack. -/
theorem ljEnergy_permute (X : Config 2 N) (σ : Equiv.Perm (Fin N)) :
    LJ2DSeparationAndWitness.ljEnergy 2 N (FormalChemResearch.Common.permute X σ) =
      LJ2DSeparationAndWitness.ljEnergy 2 N X := by
  rw [← pairSum_eq_ljEnergy, ← pairSum_eq_ljEnergy]
  exact pairSum_permute ljPaper.energy X σ

/-- Rigid-motion invariance of the Part III energy. -/
theorem ljEnergy_point2_rigid {N : ℕ} (X : Fin N → LJBochnerKernel.Point2)
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → ℝ)
    (hQ : Q ∈ orthogonalGroup (Fin 2) ℝ) :
    LJBochnerKernel.ljEnergy
        (toPoint2 (FormalChemResearch.Common.rigid (ofPoint2 X) Q a)) =
      LJBochnerKernel.ljEnergy X := by
  rw [ljEnergy_eq_pairSum, ljEnergy_eq_pairSum]
  have h : ofPoint2 (toPoint2 (FormalChemResearch.Common.rigid (ofPoint2 X) Q a)) =
      FormalChemResearch.Common.rigid (ofPoint2 X) Q a := by
    funext i k
    rfl
  rw [h]
  exact pairSum_rigid ljPaper.energy (ofPoint2 X) Q a hQ

/-- Relabeling invariance of the Part III energy. -/
theorem ljEnergy_point2_permute {N : ℕ} (X : Fin N → LJBochnerKernel.Point2)
    (σ : Equiv.Perm (Fin N)) :
    LJBochnerKernel.ljEnergy (X ∘ σ) = LJBochnerKernel.ljEnergy X := by
  rw [ljEnergy_eq_pairSum, ljEnergy_eq_pairSum]
  have h : ofPoint2 (X ∘ σ) = FormalChemResearch.Common.permute (ofPoint2 X) σ := rfl
  rw [h]
  exact pairSum_permute ljPaper.energy (ofPoint2 X) σ

end FormalChemResearch.LJ2DCrystallization
