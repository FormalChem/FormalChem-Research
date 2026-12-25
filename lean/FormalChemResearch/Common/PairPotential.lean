module

public import Chemlib.ComputationalChemistry.Equivariance

@[expose] public section
noncomputable section
namespace FormalChemResearch.Common

abbrev Config (d N : ℕ) := Fin N → Fin d → ℝ

variable {d N : ℕ}

abbrev toChemlib (X : Config 3 N) :
    Chemlib.ComputationalChemistry.Equivariance.Config (Fin N) := X

def sqDist (X : Config d N) (i j : Fin N) : ℝ :=
  (X i - X j) ⬝ᵥ (X i - X j)

def CollisionFree (X : Config d N) := ∀ i j, i ≠ j → 0 < sqDist X i j

theorem sqDist_nonneg (X : Config d N) (i j : Fin N) : 0 ≤ sqDist X i j := by
  unfold sqDist dotProduct
  exact Finset.sum_nonneg fun k _ => mul_self_nonneg ((X i - X j) k)

theorem sqDist_eq_zero (X : Config d N) (i j : Fin N) : sqDist X i j = 0 ↔ X i = X j := by
  rw [sqDist, dotProduct_self_eq_zero, sub_eq_zero]

theorem collisionFree_iff (X : Config d N) : CollisionFree X ↔ Function.Injective X := by
  constructor
  · intro h i j hij
    exact Classical.byContradiction fun hn => (h i j hn).ne' ((sqDist_eq_zero X i j).mpr hij)
  · intro h i j hij
    exact lt_of_le_of_ne (sqDist_nonneg X i j) fun he =>
      hij (h ((sqDist_eq_zero X i j).mp he.symm))

/-- Each unordered pair contributes once. The diagonal is skipped even for finite cores. -/
def pairSum (V : ℝ → ℝ) (X : Config d N) : ℝ :=
  (∑ i, ∑ j, if i = j then 0 else V (sqDist X i j)) / 2

/-- Squared-distance energy, smooth on the physical domain. -/
structure PairSpec where
  energy : ℝ → ℝ
  smooth : ContDiffOn ℝ 2 energy (Set.Ioi 0)

namespace PairSpec

/-- Force on i is this coefficient times the displacement from j to i. -/
def forceCoeff (V : PairSpec) (s : ℝ) := -2 * deriv V.energy s

def virial (V : PairSpec) (s : ℝ) := s * V.forceCoeff s

/-- Coefficient of the displacement outer product in the pair Hessian.
The identity term has coefficient -forceCoeff. -/
def radialHessian (V : PairSpec) (s : ℝ) := 4 * deriv (deriv V.energy) s

theorem differentiable (V : PairSpec) {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ V.energy s :=
  (V.smooth.contDiffAt (isOpen_Ioi.mem_nhds hs)).differentiableAt (by decide)

end PairSpec
end FormalChemResearch.Common
