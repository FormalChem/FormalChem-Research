module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ6.Hessian

@[expose] public section
set_option warningAsError false

/-! Three-dimensional, six-particle Lennard–Jones minimum in the squared-distance
normalization. The lower bound applies to every collision-free configuration.
Positive definiteness is asserted on the twelve-dimensional slice. -/

open LJ8SoundnessKernel Pure3DSubclusters
namespace Pure3DLJ6
noncomputable section

theorem minimizer_iff_general {N : ℕ} (X : Config N) :
    Minimizer X ↔ GeneralSoundnessKernel.CollisionFree X ∧
      ∀ Y : Config N, GeneralSoundnessKernel.CollisionFree Y →
        LJ2DSeparationAndWitness.ljEnergy 3 N X ≤ LJ2DSeparationAndWitness.ljEnergy 3 N Y :=
  Iff.rfl

theorem lj3d_n6_distances {X : Config 6} (h : Shape X) :
    sides.card = 12 ∧ axes.card = 3 ∧
    (∀ p ∈ sides, dist (point X p.1) (point X p.2) = edge) ∧
    (∀ p ∈ axes, dist (point X p.1) (point X p.2) = Real.sqrt 2 * edge) := by
  have hd (p : Pair) : dist (point X p.1) (point X p.2) = Real.sqrt (q X p) := by
    simp only [point,EuclideanSpace.dist_eq,Real.dist_eq,sq_abs]; rfl
  refine ⟨by decide,by decide,?_,?_⟩
  · intro p hp
    rw [hd,h.short _ hp,s,Real.sqrt_sq edge_pos.le]
  · intro p hp
    rw [hd,h.long _ hp,Real.sqrt_mul (by norm_num),s,Real.sqrt_sq edge_pos.le]

example :
    ∃ X : Config 6, Minimizer X ∧ Shape X ∧ ljEnergy X = -3267/257 ∧
      (∀ Y : Config 6, CollisionFree Y → -3267/257 ≤ ljEnergy Y) ∧
      (∀ Y : Config 6, Minimizer Y → ∃ (σ : Equiv.Perm (Fin 6)) (f : Space ≃ᵃⁱ[ℝ] Space),
        ∀ i, f (point X i) = point Y (σ i)) ∧
      Module.finrank ℝ (LinearMap.range velocity) = 12 ∧
      ∀ v : Fin 12 → ℝ, v ≠ 0 →
        0 < fderiv ℝ (fderiv ℝ (@ljEnergy 6)) X (velocity v) (velocity v) := by
  exact ⟨octahedron,octahedron_minimizer,octahedron_shape,lj3d_n6_witness.2,
    lj3d_n6_energy_lower_bound,fun _ hy => lj3d_n6_global_minimizer_unique octahedron_minimizer hy,
    slice_dimension,lj3d_n6_slice_hessian_positive⟩

end
end Pure3DLJ6
