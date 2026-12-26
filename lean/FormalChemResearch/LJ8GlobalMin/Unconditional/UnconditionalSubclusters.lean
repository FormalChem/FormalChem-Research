module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DSubclusters
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ6
public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7
public import FormalChemResearch.LJ8GlobalMin.Unconditional.LJ8UpperAndSeparation

@[expose] public section
set_option warningAsError false

/-! Three-dimensional subcluster bounds and their consequences on the LJ8 sublevel set. -/

open LJ8SoundnessKernel

namespace Pure3DLJ6

open Pure3DSubclusters

/-- The octahedron attains the sharp lower bound, is unique up to relabelling and
isometry, and has positive definite Hessian on the twelve-dimensional slice. -/
theorem lj3d_n6_main :
    ∃ X : Config 6, Minimizer X ∧ Shape X ∧ ljEnergy X = -3267/257 ∧
      (∀ Y : Config 6, CollisionFree Y → -3267/257 ≤ ljEnergy Y) ∧
      (∀ Y : Config 6, Minimizer Y → ∃ (σ : Equiv.Perm (Fin 6)) (f : Space ≃ᵃⁱ[ℝ] Space),
        ∀ i, f (point X i) = point Y (σ i)) ∧
      Module.finrank ℝ (LinearMap.range velocity) = 12 ∧
      ∀ v : Fin 12 → ℝ, v ≠ 0 →
        0 < fderiv ℝ (fderiv ℝ (@ljEnergy 6)) X (velocity v) (velocity v) :=
  ⟨octahedron, octahedron_minimizer, octahedron_shape, lj3d_n6_witness.2,
    lj3d_n6_energy_lower_bound, fun _ hy => lj3d_n6_global_minimizer_unique octahedron_minimizer hy,
    slice_dimension, lj3d_n6_slice_hessian_positive⟩

end Pure3DLJ6

namespace UnconditionalSubclusters

theorem lj3d_n5_energy_lower_bound (X : Config 5) (hx : CollisionFree X) :
    -71123847/7812500 ≤ ljEnergy X :=
  Pure3DSubclusters.lj3d_n5_energy_lower_bound X hx

theorem lj3d_n6_energy_lower_bound (X : Config 6) (hx : CollisionFree X) :
    -3267/257 ≤ ljEnergy X :=
  Pure3DLJ6.lj3d_n6_energy_lower_bound X hx

theorem lj3d_n7_energy_lower_bound (X : Config 7) (hx : CollisionFree X) :
    -165053841681/10000000000 ≤ ljEnergy X :=
  Pure3DLJ7.lj3d_n7_energy_lower_bound X hx

end UnconditionalSubclusters

namespace LJ8UpperAndSeparation

theorem lj8_sublevel_rmin_83647_unconditional
    (X : Config 8) (hfree : CollisionFree X)
    (hE : ljEnergy X ≤ -(1982148919215 : ℝ) / 100000000000)
    (i j : Fin 8) (hij : i ≠ j) : (83647 / 100000 : ℝ) ^ 2 < sqDist X i j :=
  lj8_sublevel_rmin_83647 Pure3DLJ7.lj3d_n7_energy_lower_bound X hfree hE i j hij

theorem lj8_sublevel_rmin_8364_unconditional
    (X : Config 8) (hfree : CollisionFree X)
    (hE : ljEnergy X ≤ -(1982148919215 : ℝ) / 100000000000)
    (i j : Fin 8) (hij : i ≠ j) : (8364 / 10000 : ℝ) ^ 2 < sqDist X i j :=
  lj8_sublevel_rmin_8364 Pure3DLJ7.lj3d_n7_energy_lower_bound X hfree hE i j hij

theorem lj8_sublevel_rmin_5_6_unconditional
    (X : Config 8) (hfree : CollisionFree X)
    (hE : ljEnergy X ≤ -(1982148919215 : ℝ) / 100000000000)
    (i j : Fin 8) (hij : i ≠ j) : (5 / 6 : ℝ) ^ 2 < sqDist X i j :=
  lj8_sublevel_rmin_5_6 Pure3DLJ7.lj3d_n7_energy_lower_bound X hfree hE i j hij

end LJ8UpperAndSeparation
