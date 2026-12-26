module

public import FormalChemResearch.LJ8GlobalMin.Unconditional.Pure3DLJ7.Geometry

@[expose] public section
set_option warningAsError false

/-! The three-dimensional seven-particle Lennard–Jones minimum.

The global bound uses squared distances and the untruncated potential of
`LJ8SoundnessKernel`. `Shape` specifies the full metric of a regular pentagonal
bipyramid, with the two independent squared distances left as real numbers.
The slice fixes translations and rotations relative to the rational witness.
-/

open LJ8SoundnessKernel Pure3DSubclusters
namespace Pure3DLJ7
noncomputable section

theorem lj3d_n7_minimizer_shape {X : Config 7} (h : Minimizer X) :
    ∃ σ : Equiv.Perm (Fin 7), Shape (X ∘ σ) := by
  obtain ⟨σ,hy,r⟩ := classify h
  exact ⟨σ,shape_of_region hy r⟩

theorem lj3d_n7_aligned_minimizer :
    ∃ X : Config 7, Minimizer X ∧ Shape X ∧ Near X ∧
      X - witness ∈ LinearMap.ker constraints := by
  obtain ⟨Y,h,_⟩ := attainment
  obtain ⟨σ,hy,r⟩ := classify h
  obtain ⟨X,hx,e,hs,hn⟩ := align hy r
  refine ⟨X,hx,shape_of_region hx ?_,hn,hs⟩
  constructor <;> rw [e]
  · exact r.b0
  · exact r.b1
  · exact r.b2
  · exact r.b3
  · exact r.b4
  · exact r.b5
  · exact r.b6
  · exact r.b7
  · exact r.b8
  · exact r.b9
  · exact r.b10
  · exact r.b11
  · exact r.b12
  · exact r.b13
  · exact r.b14
  · exact r.b15
  · exact r.b16
  · exact r.b17
  · exact r.b18
  · exact r.b19
  · exact r.b20

/-- The energy interval, the universal lower bound, the metric classification,
rigidity modulo permutation and affine isometry, and strict slice positivity. -/
theorem lj3d_n7_main :
    ∃ X : Config 7, CollisionFree X ∧ Minimizer X ∧ Shape X ∧
      -165053841681/10000000000 ≤ ljEnergy X ∧
      ljEnergy X < -1650538416801/100000000000 ∧
      (∀ Y : Config 7, CollisionFree Y → -165053841681/10000000000 ≤ ljEnergy Y) ∧
      (∀ Y : Config 7, Minimizer Y → ∃ σ : Equiv.Perm (Fin 7), Shape (Y ∘ σ)) ∧
      (∀ Y Z : Config 7, Minimizer Y → Minimizer Z →
        ∃ (σ : Equiv.Perm (Fin 7)) (f : Space ≃ᵃⁱ[ℝ] Space),
          ∀ i, f (point Y i) = point Z (σ i)) ∧
      X - witness ∈ LinearMap.ker constraints ∧
      Module.finrank ℝ (LinearMap.ker constraints) = 15 ∧
      ∀ V : Config 7, V ∈ LinearMap.ker constraints → V ≠ 0 →
        0 < fderiv ℝ (fderiv ℝ (@ljEnergy 7)) X V V := by
  obtain ⟨X,h,s,n,k⟩ := lj3d_n7_aligned_minimizer
  exact ⟨X,h.1,h,s,minimizer_lower h,(h.2 witness lj3d_n7_witness.1).trans_lt lj3d_n7_witness.2.2,
    lj3d_n7_energy_lower_bound,fun _ hy => lj3d_n7_minimizer_shape hy,
    fun _ _ hy hz => lj3d_n7_global_minimizer_unique hy hz,k,
    slice_dimension,lj3d_n7_slice_hessian_positive h n⟩

end
end Pure3DLJ7
